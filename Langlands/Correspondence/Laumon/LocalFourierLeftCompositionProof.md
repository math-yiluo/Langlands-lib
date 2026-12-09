# Left composition with the inverse transform

The module `Langlands.Correspondence.Laumon.LocalFourierLeftCompositionProof` proves
`LocalFourierLeftCompositionStatement` (module `Langlands.Correspondence.Laumon.LocalFourierInverse`)
as `localFourierLeftComposition`, at the universe `u` of the finite field. The statement is
Laumon (1987), (2.5.6), printed p. 169: for a nontrivial `ψ` and every compatible system `S`,
`F^(0,∞')` and the exchanged transform `F^(∞',0)` have lisse lifts `F` and `G` on all arithmetic
lisse inputs, and `a^* G(F(V))(1) ≅ V` naturally in `V`, where `a` is the coordinate reflection of
the punctured origin trait.

## Proof

The theorem is the implication `localFourierLeftCompositionChartReduction`
(`Langlands.Correspondence.Laumon.LocalFourierLeftCompositionChartReduction`, proving
`LocalFourierLeftCompositionChartReductionStatement`) applied to proofs of its four premises:

1. `localFourierConcentration` (`Langlands.Correspondence.Laumon.LocalFourierConcentrationProof`):
   `LocalFourierConcentrationStatement`, Laumon (2.4.2.2), which supplies a compatible system;
2. `localFourierOriginPhaseLift` (`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftProof`):
   `LocalFourierOriginPhaseLiftStatement`, used at the universes `u, u + 2, u + 1`;
3. `localFourierFiniteTargetPhaseLift`
   (`Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseLiftProof`):
   `LocalFourierFiniteTargetPhaseLiftStatement`, the phase at infinity of the transform at a
   finite point as a lisse lift (Laumon (2.3.2.1) (iii), (2.4.2.1) (ii)), used at the universes
   `u, u + 2, u + 1`;
4. `arithmeticFourierInversion` (`Langlands.Correspondence.Laumon.ArithmeticFourierInversionProof`):
   `ArithmeticFourierInversionStatement`, inversion of the arithmetic transform (Laumon (1.2.2.1),
   Corollaire (1.2.2.3)).

`#print axioms localFourierLeftComposition` reports `propext`, `Classical.choice` and
`Quot.sound`.
