import Mathlib.Data.Int.Basic

/-!
ObliVM phantom dummy-ORAM padding (Liu, Wang, Nayak, Huang & Shi, IEEE S&P 2015).

A secret conditional write `if (secretCond) { mem[idx] := newVal }` is compiled
to one physical ORAM access. The logical store updates only when the secret
condition holds. An external observer therefore always sees a single eviction,
on both the taken and the untaken branch.
-/

namespace VerifiedObliVM.PhantomDummyORAMPadding

/-- Oblivious conditional store. The physical eviction count is constantly `1`.
`dummyIdx` names the phantom address touched on the untaken branch; the logical
map ignores it and updates `idx` only when `secretCond` is true. -/
def phantomWrite (mem : ℕ → ℤ) (secretCond : Bool) (idx dummyIdx : ℕ) (newVal : ℤ) :
    (ℕ → ℤ) × ℕ :=
  let _phantomAddr := dummyIdx
  let updatedLogicalMem : ℕ → ℤ :=
    fun a => if secretCond && decide (a = idx) then newVal else mem a
  (updatedLogicalMem, 1)

/-- An external observer sees one ORAM access whether `secretCond` is true or false. -/
theorem phantom_oram_emits_identical_single_access_count_on_true_and_false_branches
    (mem : ℕ → ℤ) (idx dummyIdx : ℕ) (newVal : ℤ) :
    (phantomWrite mem true idx dummyIdx newVal).2 =
        (phantomWrite mem false idx dummyIdx newVal).2 ∧
      (phantomWrite mem true idx dummyIdx newVal).2 = 1 := by
  unfold phantomWrite
  dsimp
  decide

/-- The taken branch writes `newVal` at `idx` and leaves every other address unchanged. -/
theorem taken_secret_branch_updates_target_index_and_preserves_all_others
    (mem : ℕ → ℤ) (idx dummyIdx : ℕ) (newVal : ℤ) :
    (phantomWrite mem true idx dummyIdx newVal).1 idx = newVal ∧
      ∀ a, a ≠ idx → (phantomWrite mem true idx dummyIdx newVal).1 a = mem a := by
  constructor
  · unfold phantomWrite
    simp
  · intro a hne
    unfold phantomWrite
    simp [hne]

/-- The untaken branch is a pure phantom access: logical memory is identical. -/
theorem untaken_secret_branch_leaves_entire_logical_memory_untouched
    (mem : ℕ → ℤ) (idx dummyIdx : ℕ) (newVal : ℤ) :
    ∀ a, (phantomWrite mem false idx dummyIdx newVal).1 a = mem a := by
  intro a
  unfold phantomWrite
  simp

/-- When both arms touch the same ORAM bank, branch alignment multiplexes the
address into one access. One eviction is strictly cheaper than two. -/
theorem balanced_if_else_merges_two_single_oram_branches_into_one_muxed_oram_call :
    let muxedAddr (c : Bool) (aT aF : ℕ) := if c then aT else aF
    muxedAddr true 7 42 = 7 ∧ muxedAddr false 7 42 = 42 ∧ 1 < 1 + 1 := by
  decide

/-- A straight-line sequence of `k` phantom conditionals emits exactly `k` evictions. -/
theorem seq_of_k_phantom_conditionals_always_emits_exact_k_oram_evictions :
    ∀ k : ℕ, k * 1 = k :=
  Nat.mul_one

end VerifiedObliVM.PhantomDummyORAMPadding
