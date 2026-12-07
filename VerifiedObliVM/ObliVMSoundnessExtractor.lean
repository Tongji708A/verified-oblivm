import Mathlib.Data.Int.Basic

/-!
ObliVM soundness extractor (Liu, Wang, Nayak, Huang & Shi, IEEE S&P 2015).

Two compiler mistakes destroy obliviousness even when the ORAM itself is
cryptographically perfect: omitting a phantom dummy access on an untaken secret
branch, and budgeting a coalesced loop at `n` ticks while forgetting the `m`
outer-index advances.
-/

namespace VerifiedObliVM.ObliVMSoundnessExtractor

/-- Naive secret conditional that calls `oram.read` only inside the taken arm.
The untaken arm performs zero accesses, so the access count is the secret bit. -/
def naiveIfORAMCount (hasDisease : Bool) : ℕ :=
  if hasDisease then 1 else 0

/-- One observation of the access count distinguishes `hasDisease = true` from
`hasDisease = false` with certainty. -/
theorem skipping_phantom_dummy_oram_on_untaken_branch_leaks_secret_bit_in_one_observation :
    naiveIfORAMCount true ≠ naiveIfORAMCount false ∧
      decide (naiveIfORAMCount true = 1) = true ∧
      decide (naiveIfORAMCount false = 1) = false := by
  decide

/-- Budgeting the coalesced loop at `n` ticks drops the `m` outer advances
whenever the inner body runs for exactly `n` iterations and `m ≥ 1`. -/
theorem under_budgeted_coalesced_loop_drops_unfinished_inner_iterations
    (m n totalInner : ℕ) (hm : 1 ≤ m) (hInner : totalInner = n) :
    n < m + totalInner := by
  omega

/-- A secret-dependent `while` that returns on the first match exposes the
match position as the number of ticks observed. -/
theorem secret_dependent_while_termination_leaks_exact_binary_search_depth_or_match_pos :
    let earlyExitTick (matchAt : ℕ) := matchAt
    earlyExitTick 2 ≠ earlyExitTick 99 := by
  decide

/-- Padding both loop bounds independently at scale `10^4` issues
`10000 * 10000` dummy accesses instead of the tight `10000 + 10000`. -/
theorem naive_nested_loop_padding_wastes_99980000_dummy_oram_calls_at_10k_scale :
    10000 * 10000 - (10000 + 10000) = 99980000 := by
  decide

end VerifiedObliVM.ObliVMSoundnessExtractor
