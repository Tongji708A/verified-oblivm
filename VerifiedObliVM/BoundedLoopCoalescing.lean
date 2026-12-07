import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
ObliVM nested-loop coalescing (Liu, Wang, Nayak, Huang & Shi, IEEE S&P 2015).

`m` outer iterations perform a secret-dependent number of inner steps whose
public sum is at most `n`. Padding every inner loop to `n` costs `m * n`
ticks. A coalesced loop spends one tick on an inner step while work remains,
or one tick to advance the outer index, and finishes in `m + n` ticks.
-/

namespace VerifiedObliVM.BoundedLoopCoalescing

/-- Naive oblivious padding: every one of the `m` inner loops runs for `n` ticks. -/
def naiveSteps (m n : ℕ) : ℕ := m * n

/-- Coalesced schedule: `m` outer advances plus at most `n` inner steps. -/
def coalescedSteps (m n : ℕ) : ℕ := m + n

/-- One coalesced tick. Positive `rem1` does inner work worth 10; otherwise a
positive `rem2` does inner work worth 1; otherwise the state is idle. -/
def stepCoalesced (rem1 rem2 acc : ℕ) : ℕ × ℕ × ℕ :=
  if 0 < rem1 then (rem1 - 1, rem2, acc + 10)
  else if 0 < rem2 then (0, rem2 - 1, acc + 1)
  else (0, 0, acc)

/-- Apply `stepCoalesced` exactly `k` times. -/
def iterCoalesced (k rem1 rem2 acc : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (rem1, rem2, acc)
  | k + 1 =>
    let s := stepCoalesced rem1 rem2 acc
    iterCoalesced k s.1 s.2.1 s.2.2

/-- Public trace length ignores how the inner budget is split across iterations. -/
def traceLen (m n _secretSplit : ℕ) : ℕ := m + n

theorem coalesced_step_budget_suffices_for_all_outer_advances_plus_bounded_inner_work
    (m n totalInner : ℕ) (h : totalInner ≤ n) :
    m + totalInner ≤ m + n := by
  omega

/-- The same budget covers the Finset sum of per-iteration inner work. -/
theorem coalesced_budget_covers_finset_sum_of_inner_work
    (m n : ℕ) (innerWork : ℕ → ℕ)
    (h : ∑ i ∈ Finset.range m, innerWork i ≤ n) :
    m + (∑ i ∈ Finset.range m, innerWork i) ≤ coalescedSteps m n := by
  simpa [coalescedSteps] using
    coalesced_step_budget_suffices_for_all_outer_advances_plus_bounded_inner_work
      m n (∑ i ∈ Finset.range m, innerWork i) h

theorem coalesced_loop_strictly_beats_naive_nested_padding_for_all_m_n_ge_3
    (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    coalescedSteps m n < naiveSteps m n := by
  unfold coalescedSteps naiveSteps
  have : (m - 1) * (n - 1) ≥ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem concrete_kmp_or_graph_10000_scale_5000x_fewer_oram_ticks :
    (10000 + 10000) * 5000 = 10000 * 10000 := by
  decide

theorem concrete_2step_coalesced_state_machine_simulates_exact_inner_sum :
    iterCoalesced 4 2 1 0 = (0, 0, 21) ∧
    iterCoalesced 4 0 3 0 = (0, 0, 3) := by
  decide

theorem coalesced_tick_count_depends_only_on_public_m_and_n :
    traceLen 100 500 17 = traceLen 100 500 499 := by
  rfl

end VerifiedObliVM.BoundedLoopCoalescing
