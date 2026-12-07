# The vanishing cycles at the origin of the transform of `j_!F[1]`

Module `Langlands.Correspondence.Laumon.FourierZeroExtendedShiftOriginCyclesProof`, namespace
`Langlands.Henniart.Laumon`.

## Result

`fourierZeroExtendedShiftOriginCycles : FourierZeroExtendedShiftOriginCyclesStatement.{u}`. The
statement is in the module `LocalFourierExchangedDoubleTransformReduction`. Take a finite field
`k`, a prime `ℓ ≠ char k`, a nontrivial character `ψ` and a compatible system `S` of local
Fourier data. The statement asks for a functor `Y` from lisse sheaves on `𝔾_m` to lisse sheaves
on the punctured trait `η₀` at the origin, and a natural map
`q : 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F)`, such that:

- `Y` lifts the local Fourier transform `F^(∞',0)` (the phase `.infinityZero`) on the inputs
  `F|η_∞'`;
- for every `F`, the cone of `q F` is pulled back from the base along `b : T₀ ⟶ Spec k`: there
  is a distinguished triangle `Lb^* P ⟶ 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F) ⟶ Lb^* P[1]` whose
  second arrow is `q F`.

This is Laumon (1987), (2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160, with
Lemme (2.4.2.1) (ii), printed p. 162. Laumon uses this combination in (2.5.6), printed p. 169,
and the statement takes it with the two lines exchanged.

## Proof

The proof applies one implication to two theorems:

- `fourierZeroExtendedShiftOriginCyclesReduction`
  (`Langlands.Correspondence.Laumon.FourierOriginCyclesReductionProof`) proves
  `FourierZeroExtendedShiftOriginCyclesReduction` (module `FourierOriginCyclesInputs`). This
  implication says that `FourierOriginVanishingCyclesStatement` in universes
  `(u, u + 2, u + 1)` and `LocalFourierInfinityZeroNaturalStalkStatement` in universe `u`
  together imply `FourierZeroExtendedShiftOriginCyclesStatement` in universe `u`. Its proof
  applies the first input to the functor `F ↦ j_!F[1]` and builds a natural isomorphism
  `(j_!F[1])|η_∞ ≅ (F|η_∞)[1]`. With this representative, the second input turns the
  identification of the monodromy of `Y(F)` with `R⁻¹Φ(B_{j_!F[1]}[1])_{(∞, s̄)}` into a lift of
  `F^(∞',0)`.
- `fourierOriginVanishingCycles`
  (`Langlands.Correspondence.Laumon.FourierOriginVanishingCyclesProof`) proves
  `FourierOriginVanishingCyclesStatement`, the natural form of (2.3.2) and (2.3.2.1) (iii) at the
  origin. The proof applies `fourierOriginVanishingCyclesReduction` to
  `curvePerverseOriginGenericCone` and `fourierOriginFiniteChartComparison`. The theorem is
  universe-polymorphic in `u v w`. Here it is used at `(u, u + 2, u + 1)`, the universes
  that the implication requires.
- `localFourierInfinityZeroNaturalStalk`
  (`Langlands.Correspondence.Laumon.LocalFourierInfinityZeroNaturalStalkProof`) proves
  `LocalFourierInfinityZeroNaturalStalkStatement`, the natural stalk form of (2.4.2.1) (ii).

The first input gives one system on the finite chart over the origin. The second input holds
for every system and every local system, so it applies to that system.
