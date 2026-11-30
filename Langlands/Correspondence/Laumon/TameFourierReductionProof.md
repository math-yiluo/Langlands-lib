# Reduction of the Kummer, Gauss and Fourier formulas to their inputs

The module `Langlands.Correspondence.Laumon.TameFourierReductionProof` proves
`Langlands.Henniart.Laumon.KummerGaussFourierReductionStatement` of
`Langlands.Correspondence.Laumon.TameFourierInputs` (theorem `kummerGaussFourierReduction`).
That statement says the five inputs stated there imply `KummerGaussFourierStatement`
(Laumon 1987, Lemme (1.4.3.1) and Proposition (1.4.3.2), p. 150).

## Proof

`KummerGaussFourierStatement` has seven clauses. The proof gets them as follows.

1. `K_χ` and `K_{χ⁻¹}` are bounded constructible complexes in degree `0`. This is
   `boundedConstructible_kummerLine` of `Langlands.Correspondence.Laumon.KummerLineConstructible`,
   applied to `χ` and `χ⁻¹`. It uses no input.
2. Cleanliness `Rj_* K_χ ≅ j_! K_χ`. The theorem
   `isCompl_range_affineLineZero_puncturedLineInclusion` says that the origin
   `affineLine.zero k` and the punctured line `puncturedLineInclusion k` have complementary images
   in the affine line. The zero section is the zero locus of the coordinate
   (`AffineSpace.range_zeroSection`), and `𝔾_m` is the basic open where the coordinate is
   invertible. The input `KummerLineBoundaryVanishingStatement` gives `Li₀^* (Rj_* K_χ) = 0`,
   where `i₀ = (fourierOrigin k).left` is `affineLine.zero k`. The criterion
   `nonempty_rightDerivedLowerStar_iso_lowerShriek_of_isZero` of
   `Langlands.Correspondence.Laumon.BoundaryVanishingClean` then gives the isomorphism.
3. The Gauss rank, the transform of `j_! K_χ[1]` and the punctual and constant formulas are the
   inputs `GaussLineRankStatement`, `KummerFourierTransformStatement`,
   `ArithmeticFourierPunctualStatement` and `ArithmeticFourierConstantStatement`. The Gauss rank
   and the Kummer transform use `ψ ≠ 1` and `χ ≠ 1`. The punctual and constant formulas use only
   `ψ ≠ 1` and hold for every `χ` in the target.
