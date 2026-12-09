# Exchanged composition with the inverse transform

The module `Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionProof` proves
`LocalFourierExchangedCompositionStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierInverse`) as `localFourierExchangedComposition`, at
the universe `u` of the finite field. The statement is Laumon (1987), (2.5.6), printed p. 169:
for a nontrivial `ψ` and every compatible system `S`, `F^(0,∞')` has a lisse lift `F` on all
arithmetic lisse inputs, the exchanged transform `F^(∞',0)` has a lisse lift `G` on the inputs at
the dual infinity with all slopes `< 1`, and `a'^* F(G(W))(1) ≅ W` naturally in such `W`, where
`a'` is the coordinate reflection of the punctured dual infinity trait.

## Proof

The theorem is the implication `localFourierExchangedCompositionReduction`
(`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction`, proving
`LocalFourierExchangedCompositionReduction`) applied to proofs of its four premises:

1. `localFourierConcentration` (`Langlands.Correspondence.Laumon.LocalFourierConcentrationProof`):
   `LocalFourierConcentrationStatement`, Laumon (2.4.2.2);
2. `arithmeticFourierInversion` (`Langlands.Correspondence.Laumon.ArithmeticFourierInversionProof`):
   `ArithmeticFourierInversionStatement`, Laumon (1.2.2.1) and Corollaire (1.2.2.3);
3. `inversionTargetInfinityRestriction`
   (`Langlands.Correspondence.Laumon.InversionTargetInfinityRestrictionProof`):
   `InversionTargetInfinityRestrictionStatement`, the inversion target at infinity;
4. `localFourierExchangedDoubleTransform`
   (`Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformProof`):
   `LocalFourierExchangedDoubleTransformStatement`, the exchanged analogue of Laumon (2.5.6).

`#print axioms localFourierExchangedComposition` reports `propext`, `Classical.choice` and
`Quot.sound`.
