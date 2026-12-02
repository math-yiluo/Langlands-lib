# Reduction of the acyclicity statement at infinity to its inputs

The module `Langlands.Correspondence.Laumon.InfiniteChartAcyclicityReductionProof` proves
`Langlands.Henniart.Laumon.InfiniteFourierChartAcyclicityReductionStatement` of
`Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs` (theorem
`infiniteFourierChartAcyclicity_of_inputs`). That statement says that
`InfiniteFourierTorsionAcyclicityStatement` and `InfiniteFourierLisseVanishingStatement` imply
`InfiniteFourierChartAcyclicityStatement` (module `Langlands.Correspondence.Laumon.KernelAcyclicity`).

## Proof

Fix a finite field `k`. `InfiniteFourierChartAcyclicityStatement` asks for three things.

1. `InfiniteFourierTorsionAcyclicity k`: this is `InfiniteFourierTorsionAcyclicityStatement`
   at `k`.
2. For a prime `ℓ ≠ char k`, a character `ψ ≠ 1` and a bounded constructible `K` on `A`, the
   special restriction of the extended kernel on the strict chart at `∞'` is zero: this is
   `isZero_infiniteFourierChartKernel_special ℓ ψ K` of the module
   `Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction`, which holds for every `ψ`.
   The `let` bindings of the target unfold definitionally to its type.
3. For an open `U ⊆ A` on which the cohomology sheaves of `K` are lisse, the vanishing cycles
   restrict to zero on `U × s̄_∞'`: this is `InfiniteFourierLisseVanishingStatement` applied to
   `k`, `ℓ`, `ψ`, `ψ ≠ 1`, `K`, `U` and the lissity hypothesis.

The theorem reports only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
