# The double transform of an extension computes `F^(0,∞')` of `F^(∞',0)`

The module `Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformProof` proves
`LocalFourierExchangedDoubleTransformStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction`) as
`localFourierExchangedDoubleTransform`, at the universe `u` of the finite field. The statement is
the exchanged analogue of Laumon (1987), (2.5.6), printed p. 169: for a nontrivial `ψ` and a
compatible system `S` there is a functor `Can` from the lisse sheaves at `∞'` to the lisse sheaves
on `𝔾_m`, whose composite with the restriction to `η_∞'` is isomorphic to the identity, such that
for every lisse lift `G` of `F^(∞',0)` on the inputs with all slopes `< 1` the functor
`W ↦ 𝓗⁻¹(FTψ(FTψ(j_!Can(W)[1])))|η_∞` lifts `F^(0,∞')` on the inputs `G(W)`. Its Markdown page
explains the formulation.

## Proof

The theorem is the implication `localFourierExchangedDoubleTransformReduction`
(`Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction`, proving
`LocalFourierExchangedDoubleTransformReduction`) applied to proofs of its four premises:

1. `localFourierOriginPhaseLift` (`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftProof`):
   `LocalFourierOriginPhaseLiftStatement`, used at the universes `u, u + 2, u + 1` that the
   implication requires;
2. `fourierZeroExtendedShiftOriginCycles`
   (`Langlands.Correspondence.Laumon.FourierZeroExtendedShiftOriginCyclesProof`):
   `FourierZeroExtendedShiftOriginCyclesStatement`, the vanishing cycles at the origin of the
   first transform (Laumon (2.3.2.1) (iii), (2.4.2.1) (ii));
3. `fourierZeroExtensionRanks` (`Langlands.Correspondence.Laumon.FourierZeroExtensionRanksProof`):
   `FourierZeroExtensionRanksStatement`, the transform of `j_!F[1]` (Laumon, Corollaire (2.3.1.3));
4. `fourierZeroExtendedShiftTame` (`Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameProof`):
   `FourierZeroExtendedShiftTameStatement`, Laumon (2.5.5).

`#print axioms localFourierExchangedDoubleTransform` reports `propext`, `Classical.choice` and
`Quot.sound`.
