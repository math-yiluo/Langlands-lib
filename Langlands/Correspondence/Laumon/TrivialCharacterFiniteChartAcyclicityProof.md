# Acyclicity of the Fourier kernel of the trivial character on the finite chart

The module `Langlands.Correspondence.Laumon.TrivialCharacterFiniteChartAcyclicityProof` proves
`TrivialCharacterFiniteChartAcyclicityStatement` of
`Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement` as the theorem
`trivialCharacterFiniteChartAcyclicity`, in universe `u`. Let `k` be a finite field, `ℓ ≠ char k`
a prime, `κ` a finite field with a `k`-algebra structure, `a ∈ κ` and `K` a bounded constructible
`ℚ̄_ℓ`-complex on the affine line `A`. For the trivial character, the vanishing cycles
`finiteFourierChartVanishingCycles ℓ 1 a K` of the shifted extended Fourier kernel on the chart
at the finite target point with branch `a` are zero on the whole special fibre.

## Source

The kernel is `B_K[1]`, with `B_K` the complex of Laumon (1987), (2.3.2.1)(iii), printed p. 160.
For the trivial character it is pulled back from the source projective line. The vanishing then
follows from `isZero_vanishingCycles_projectiveLine_constantFamily` of
`Langlands.Correspondence.Laumon.ProperCurveConstantFamilyVanishingCycles`. That theorem is an
`ℓ`-adic analogue, for bounded constructible `ℚ̄_ℓ`-complexes on `ℙ¹_k`, of the universal local
acyclicity of SGA 4½, *Th. finitude*, Corollaire 2.16 (printed p. 243). The exposé assumes
throughout a noetherian base scheme and a left noetherian coefficient ring annihilated by an
integer invertible on the base (opening paragraph, printed p. 233), and Corollaire 2.16 takes the
base to be the spectrum of a field. The `ℚ̄_ℓ` version is not deduced from it: it is proved
through `isIso_chartSpecialization_of_properCurve_constantFamily`, which follows the argument of
Lemme 2.15 (printed p. 243).

## Notation

`D = ℙ¹_k` is the source projective line, `j₀ : A ↪ D` the standard chart
`fourierDualChart k`, and `D × A'` the scheme `ℙ¹_{A'}` of
`fourierProjectionCompactification k`, with proper projection
`finiteFourierProjection k : D × A' ⟶ A'` and projection
`q = fourierSourceLineProjection k : D × A' ⟶ D`. `S_a = Spec (endRing κ)` is the target
trait with `b_a = finiteFourierTargetTrait k κ a : S_a ⟶ A'`. The finite chart is
`X_a = (D × A') ×_{A'} S_a`, with projections `fst : X_a ⟶ D × A'` and `f : X_a ⟶ S_a`.

## Contents

- `finiteFourierTargetTrait_comp_structure`: the composite `S_a ⟶ A' ⟶ Spec k` is the map given
  by `k → κ → endRing κ`. The polynomial evaluation defining `b_a` restricts to this ring map on
  constants (`affineLine.isoSpecPolynomial_inv_over`).
- `isPullback_finiteFourierChart_sourceLine`: `X_a`, with `fst ≫ q : X_a ⟶ ℙ¹_k` and `f`, is the
  base change of `ℙ¹_k ⟶ Spec k` along `S_a ⟶ Spec k`. The proof pastes the defining square of
  `X_a` with the Cartesian square of the projective line under the base change `A' ⟶ Spec k`
  (`Scheme.isPullback_overProjectiveLineMap`), and rewrites the bottom map with the previous
  lemma.
- `trivialCharacterFiniteChartAcyclicity`: let `N = j₀_! K` on `D`. By
  `fourierKernelZeroExtensionOneIso` of `Langlands.Correspondence.Laumon.TrivialCharacterFourierKernel`,
  `B_K ≅ q^* N` for `ψ = 1`. Its underlying complex is identified with `Lq^* N` by the
  compatibility of the bounded constructible pullback with the inclusion
  (`boundedConstructibleUpperStarCompatibility`). Pulling back the shift along `fst` and
  commuting derived pullback with the shift and with composition gives an isomorphism
  `finiteFourierChartKernel ℓ 1 a K ≅ (L(fst ≫ q)^* N)[1]`. By
  `isZero_vanishingCycles_iff_of_iso` it suffices that the vanishing cycles of the right side are
  zero. This is `isZero_vanishingCycles_projectiveLine_constantFamily` for the Cartesian square
  `isPullback_finiteFourierChart_sourceLine`, the complex `N` and `n = 1`.

The theorem has exactly the type `TrivialCharacterFiniteChartAcyclicityStatement.{u}`. It does
not use the acyclicity on the affine part of the chart (`FiniteFourierChartAcyclicityStatement`):
the proper-curve theorem applies to the whole projective line at once.
