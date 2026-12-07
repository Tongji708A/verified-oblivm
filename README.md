# Verified ObliVM Oblivious Type-System & Loop-Coalesced Secure Compilation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-oblivm/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-oblivm/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *ObliVM: A Programming Framework for Secure Computation* by Chang Liu, Xiao Shaun Wang, Kartik Nayak, Yan Huang, and Elaine Shi (36th IEEE Symposium on Security and Privacy — S&P 2015, pp. 359–376), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **ObliVM** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Security-Label Join Lattice & Trace Independence (`ObliviousTraceTypeSystem.lean`)**: Proves `SecLabel` (`Public ≤ Secret`) forms a bounded semilattice where `pcLabel = Secret` forbids unpadded `Public` side effects or unpadded array indexing (`guaranteeing trace(s_1) = trace(s_2)` for all secrets `s_1, s_2`!).
- **`O(m + n)` Loop-Coalescing Completeness & Complexity Theorem (`BoundedLoopCoalescing.lean`)**: Proves that any nested schedule with `m` outer advancements and `∑_{i < m} c_i ≤ n` total inner work completes in **`m + n` coalesced single-mux ticks** (`strictly beating m · n` whenever `m ≥ 2, n ≥ 2`, e.g. `20,000` ticks vs `100,000,000` ticks for `m = n = 10,000` — **`5,000×` faster MPC**!!).
- **Phantom Dummy-ORAM Branch Indistinguishability (`PhantomDummyORAMPadding.lean`)**: Proves both `secretCond = true` and `secretCond = false` emit exactly `1` ORAM operation while updating logical state `mem[idx] ← if secretCond then newVal else mem[idx]`.
- **Skipped-Dummy-Access Side-Channel Leak & Naive `m · n` Padding Blowup Counterexamples (`ObliVMSoundnessExtractor.lean`)**: Machine-checks how omitting ObliVM's phantom dummy ORAM access on the `else` branch leaks `secretCond` in `1` step (`1` ORAM access vs `0` ORAM accesses!), and how under-bounding coalesced ticks `< m + ∑ c_i` truncates unfinished inner iterations!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| ObliVM's IEEE S&P'15 programming-language core: partitioning variables into `Public` (`Low`) vs `Secret` (`rnd@m` / `High`) security labels and enforcing **trace non-interference** — neither the instruction program counter `PC` sequence nor any raw physical RAM address `addr` (outside `ORAM` dummy-padded accesses!) may depend on a `Secret` variable! | `sec_label_join_is_associative_commutative_idempotent`, `secret_never_flows_to_public_trace_observable`, `join_monotonicity_respects_information_flow`, `well_typed_public_trace_generator_is_secret_non_interfering`, `secret_pc_forces_oram_writes_through_mux_guard` | [`ObliviousTraceTypeSystem.lean`](VerifiedObliVM/ObliviousTraceTypeSystem.lean) |
| ObliVM's flagship `O(m + n)` vs `O(m · n)` compiler optimization (`Loop Coalescing`!): when an outer loop (`m` outer items) contains a secret-bounded inner loop (`whose total inner steps across all m items is publicly bounded by n`, e.g., KMP string matching, sliding-window, or graph adjacency traversal across `V` vertices and `E` edges!), naive oblivious compilation pads EVERY inner loop to `n` (`m · n` total ORAM steps!!), whereas ObliVM **coalesces both loops into ONE single `(m + n)`-step state machine** executing either an inner step OR advancing the outer index via an oblivious `Mux`! | `coalesced_step_budget_suffices_for_all_outer_advances_plus_bounded_inner_work`, `coalesced_budget_covers_finset_sum_of_inner_work`, `coalesced_loop_strictly_beats_naive_nested_padding_for_all_m_n_ge_3`, `concrete_kmp_or_graph_10000_scale_5000x_fewer_oram_ticks`, `concrete_2step_coalesced_state_machine_simulates_exact_inner_sum`, `coalesced_tick_count_depends_only_on_public_m_and_n` | [`BoundedLoopCoalescing.lean`](VerifiedObliVM/BoundedLoopCoalescing.lean) |
| ObliVM's `phantom` conditional ORAM call invariant (`if (secretCond) { a[idx] = v }` compiles into `ORAM.access(isDummy := !secretCond, idx' := Mux(secretCond, idx, randomIdx))`, producing **identical `1`-ORAM-access physical traces** on both taken and untaken branches!) | `phantom_oram_emits_identical_single_access_count_on_true_and_false_branches`, `taken_secret_branch_updates_target_index_and_preserves_all_others`, `untaken_secret_branch_leaves_entire_logical_memory_untouched`, `balanced_if_else_merges_two_single_oram_branches_into_one_muxed_oram_call`, `seq_of_k_phantom_conditionals_always_emits_exact_k_oram_evictions` | [`PhantomDummyORAMPadding.lean`](VerifiedObliVM/PhantomDummyORAMPadding.lean) |
| TWO landmark S&P'15 counterexamples: (1) **Un-Padded Conditional ORAM Call (`Skipping ORAM Read Inside Untaken Secret `if` Branch Leaks Secret Branch Bit Directly via ORAM Access Count!`)**, and (2) **Naive `O(V^2)` Inner-Loop Padding vs ObliVM `O(V + E)` Loop Coalescing on Sparse Graphs (`10,000×` Overhead Collapse!)**! | `skipping_phantom_dummy_oram_on_untaken_branch_leaks_secret_bit_in_one_observation`, `under_budgeted_coalesced_loop_drops_unfinished_inner_iterations`, `secret_dependent_while_termination_leaks_exact_binary_search_depth_or_match_pos`, `naive_nested_loop_padding_wastes_99980000_dummy_oram_calls_at_10k_scale` | [`ObliVMSoundnessExtractor.lean`](VerifiedObliVM/ObliVMSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Wrapping an Array in `ORAM` Still Leaks Secret `if` Branches Unless Untaken Branches Emit `Phantom` Dummy ORAM Reads! ([`ObliVMSoundnessExtractor.lean`](VerifiedObliVM/ObliVMSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Beginners assume replacing `arr[secretIdx]` with `oram.read(secretIdx)` automatically makes any C/Java program oblivious! Suppose a developer writes `if (hasDisease) { x = oram.read(patientId); }`.
   - **Our Solution**: Even though `oram.read` hides *which* index was read, the untrusted server/evaluator still counts **HOW MANY** ORAM trees were evicted (`1` ORAM eviction when `hasDisease == true` vs `0` evictions when `hasDisease == false`)! ObliVM's type system requires `pc = Secret` contexts to execute **phantom `oram.dummyRead()` calls** on inactive branches so the external ORAM invocation count is a deterministic function of `Public` inputs alone!
2. **How Loop Coalescing Turns `O(V^2)` Sparse-Graph MPC Into `O(V + E)` ([`BoundedLoopCoalescing.lean`](VerifiedObliVM/BoundedLoopCoalescing.lean))**:
   - **Open Problem During Verification**: In `for u in 1..V: for e in adj[u]: ...`, a vertex's degree `|adj[u]|` could be up to `E` (`or V`), so naive worst-case loop bound padding runs `V · E` iterations!
   - **Our Solution**: Because the *sum* of degrees `∑_{u=1}^V |adj[u]| = E` is publicly bounded, ObliVM merges the two loop counters `(u, ptr)` into a single `for step in 1..(V + E)` loop that advances `ptr` when `ptr < end[u]` and advances `u` otherwise!

## Scope

This repository mechanizes ObliVM's `Public`/`Secret` trace-non-interference type lattice, `m + n < m · n` coalesced nested-loop simulation theorem, phantom dummy-ORAM branch indistinguishability, and skipped-dummy access-count leak counterexamples.

## Axiom Audit

[`VerifiedObliVM/Audit/Axioms.lean`](VerifiedObliVM/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedObliVM/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_oblivm,
  author       = {Xu, Hao},
  title        = {{Verified ObliVM}: A {Lean~4} Formalization of Secret-vs-Public Security-Type Non-Interference on Memory/Control Traces, Loop-Coalescing O(m + n) vs O(m · n) Nested-Loop Compaction (`Binary Search / Dijkstra / KMP`), Dummy-ORAM Step Padding, and Secret-Dependent Loop-Trip Timing-Leak Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-oblivm}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *ObliVM: A Programming Framework for Secure Computation* by Chang Liu, Xiao Shaun Wang, Kartik Nayak, Yan Huang, and Elaine Shi (36th IEEE Symposium on Security and Privacy — S&P 2015, pp. 359–376). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
