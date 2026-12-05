# Global equivariant forms of relative cochains on the Harris CM ball cover

The module `Langlands.Shimura.PEL.HarrisTaylorCMCochainForms` sends a relative Lie algebra cochain
of the norm-one pair with values in `Forms ⊗ Wχ` to a global smooth form on the ball cover
`Ball × G(𝔸_f)` of the Harris CM Shimura variety. The global form is equivariant under the cover
group. The map commutes with the differentials, so it induces a map
`cmHarrisCochainCohomologyMap` from relative Lie algebra cohomology to the cohomology of the
complex of global sections of the sheaf of equivariant forms. That complex is
`sectionsComplex (cmHarrisFormComplex D C U hpos ρF)`. Its homology is the target of the
Library's Betti–de Rham isomorphism `cmHarrisComplexBettiDeRhamEquiv`.

The construction is the inverse direction of the isomorphism of Borel and Wallach, *Continuous
cohomology, discrete subgroups, and representations of reductive groups* (2nd ed., 2000),
Chapter VII, 2.3–2.5, printed pp. 140–141. There `Γ`-invariant forms on `X = G/K` with values
in `E` are identified with relative cochains `C*(𝔤, K; C^∞(Γ\G) ⊗ E)`. A form `ω` corresponds
to `g ↦ ρ(g)⁻¹ ω(g)` evaluated on the left-invariant frame. Here the adelic forms are cut into
the slices `x ↦ f(x, g)` for `g ∈ G(𝔸_f)`, as in Borel and Jacquet, *Automorphic forms and
automorphic representations* (Corvallis, 1979), §4.3, printed p. 195. Each slice is a smooth
function on a quotient `Δ \ G¹` of the norm-one group. The Library's `harrisCochainForm`
writes the slice of a cochain as a form on the ball.

This file proves no injectivity statement for `cmHarrisCochainCohomologyMap`.

## Notation

- `G(ℝ) = HarrisRealGroup (r + 1) I d` and `G¹ = HarrisUnitaryGroup (r + 1) I d`, with the unitary
  inclusion `j : G¹ → G(ℝ)`. `G(𝔸_f)` is the group of finite-adelic points of the rational
  involution of `D`, and `K_f` is the finite-adelic subgroup of the small level `U`.
- `Forms` is the space of automorphic forms of central character `χ` fixed by `K_f`, with the
  compact action `cmHarrisLevelUnitaryKAction` and Lie action `cmHarrisLevelUnitaryLieAction` of
  the norm-one pair `harrisUnitaryStabilizerPair (r + 1) I d`.
- `Wχ = D.coefficientCharacterVectors C z χ⁻¹ ρ` is the space of coefficient vectors of central
  character `χ⁻¹` in `Wℂ = ℂ ⊗_K W`. `ρc` and `ξc` are the actions of `G¹` and its complexified
  Lie algebra on `Wℂ`.
- `Δ(g) = cmHarrisComponentLattice D C U 1 g` is the component lattice of the slice at `g`.
- `hpos` is the hypothesis that every element of `G(ℝ)` has a positive multiplier. Under it the
  Library's `harrisNormOne hpos a` normalizes `a ∈ G(ℝ)` into `G¹`.

## A generic lemma on the ball

- `extDeriv_harrisCochainForm`: for a subgroup `Δ` of `G¹`, let `c` and `c'` be relative cochains
  with values in `harrisUnitarySmoothQuotient Δ ⊗ W`, with `c'` equal to the Chevalley–Eilenberg
  differential of `c`. On the ball, the exterior derivative of `harrisCochainForm c` is
  `harrisCochainForm c'`. The proof uses the Library's identification of ball forms with
  invariant cochains (`chevalleyEilenbergDifferential_harrisInvariantsCochain`,
  `harrisInvariantsCochain_injective`).

## Maps from relative cohomology to the homology of a complex

Let `P` be a Harish-Chandra pair with a module `V`, and let `X` be a cochain complex of
`ℂ`-modules indexed by `ℕ`. Let `s q : P.cochains ρ π q →ₗ[ℂ] X.X q` be linear maps such that
`d (s q c) = s (q + 1) c'` whenever `c'` is the Chevalley–Eilenberg differential of `c`.

- `relativeCocycleHom`, `relativeCocycleHomology`: the restriction of `s q` to cocycles, and its
  composite into the homology of `X`.
- `relativeCocycleHomology_coboundary`: coboundaries map to zero.
- `relativeCohomologyToHomology q : P.cohomology ρ π q →ₗ[ℂ] X.homology q` is the induced map on
  the quotient. `relativeCohomologyToHomology_mk` gives its value on the class of a cocycle.
- `exists_d_eq_of_relativeCocycleHomology_eq_zero`: if the class of a cocycle `u` of degree
  `n + 1` maps to zero, then `s (n + 1) u = d b` for some `b ∈ X.X n`.
- `eq_zero_of_relativeCocycleHomology_eq_zero`: if the class of a cocycle `u` of degree `0` maps
  to zero, then `s 0 u = 0`.

The two element statements come from the refinement criterion
`HomologicalComplex.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements`, applied to the map
`ℂ → X.X q` with value `s q u` at `1`.

## Coefficients and slices

- `cmHarrisCoefficientCoordinates K W : Wℂ ≃ₗ[ℂ] (CoefficientIndex K W → ℂ)` gives the
  coordinates in the chosen basis of `W`. By `cmHarrisCoefficientCoordinates_rational`, the real
  coefficient action of a rational similitude becomes the matrix action
  `cmHarrisComplexCoefficientAction D ρ` in these coordinates.
- `cmHarrisCharacterCoefficientInclusion`: the inclusion `Wχ → Wℂ` as a map of modules over the
  norm-one pair.
- `cmHarrisSliceIntertwiner D C χ U g`: the slice restriction `cmHarrisSliceRestriction D C χ 1 g`
  from `Forms` to `harrisUnitarySmoothQuotient Δ(g)`, as a map of modules over the norm-one
  pair. `cmHarrisSliceTensor` is its tensor product with the coefficient inclusion.

## Evaluation and its transformation law

- `cmHarrisFormEval h g : Forms ⊗ Wχ →ₗ[ℂ] Wℂ` is the value at `h ∈ G¹` of the slice at `g`
  followed by the Library's `harrisUnitaryTensorToInduced`. By `cmHarrisFormEval_tmul` it sends
  `f ⊗ w` to `f(j h, g) • ρc(h) w`.
- `cmHarrisFormEval_mul_level`: evaluation does not change when `g` is replaced by `g k` with
  `k ∈ K_f`.
- `cmHarrisRealPoint_rational`, `cmHarrisRealPoint_splitScalar`: the real point of a rational
  similitude is its diagonal image. The real point of a split real scalar is the scalar point.
- `cmHarrisRootScalar a`: the positive scalar `√|ν(a)|`.
- `cmHarrisRealCoefficientRep_splitScalar`: a split positive scalar `s` acts on `Wχ` by `χ⁻¹(s)`.
- `cmHarrisFormEval_rational` (**transformation law**): for a rational similitude `γ` with real
  image `a`, `h ∈ G¹`, `g ∈ G(𝔸_f)` and `k ∈ K_f`,
  `Eval(harrisNormOne hpos a · h, γ g k⁻¹) = ρ(a) Eval(h, g)`. Write `s = √|ν(a)|`. Then
  `j(harrisNormOne hpos a · h) = a · j h · s⁻¹`. Three facts combine. Forms are left invariant
  under rational points and right invariant under `K_f`. The scalar `s⁻¹` contributes `χ(s⁻¹)`
  through the form, and `χ⁻¹(s⁻¹)` through the coefficient vector. The two scalars cancel.

## The global form of a relative cochain

- `cmHarrisCochainFormAt c g`: the form on the ball of the slice at `g` of `c`, namely
  `harrisCochainForm` of `cmHarrisSliceTensor g ∘ c`, written in coordinates.
  `cmHarrisCochainFormAt_apply` gives its value on the ball in terms of `cmHarrisFormEval`, and
  `cmHarrisCochainFormAt_of_not_mem` shows it vanishes off the ball.
- `cmHarrisCochainFormAt_frame`: for a relative cochain `c`, the value of the form at `h · o` on
  the frame vectors `harrisBallFrame h Y` is the coordinate vector of `Eval(h, g)(c(Y))`.
- `cmHarrisCochainFormAt_mul_level`: the slice form at `g k`, `k ∈ K_f`, equals the slice form at
  `g`.
- `cmHarrisSliceTensor_comp_mem_cochains`: the slice of a relative cochain is a relative cochain of
  the slice module.
- `cmHarrisCochainGlobalForm c`: the form `(z, g) ↦ cmHarrisCochainFormAt c g z` on the preimage
  of the whole space in the ball cover.
- `cmHarrisCochainGlobalForm_mem`: for a relative cochain `c`, the global form is a global section
  of the sheaf of smooth forms that are equivariant under the cover group, for the action
  `cmHarrisCoverAction` and the coefficient `cmHarrisCoverCoefficient D U ρF`. There are two
  parts to the proof.
  - Local smoothness: near `(z, g)` the global form equals the smooth slice form at `g`, by right
    invariance under `K_f`.
  - Equivariance: write the tangent vectors as frame vectors with `exists_harrisBallFrame_eq`,
    then apply `cmHarrisCochainFormAt_frame` and the transformation law.
- `slice_cmHarrisCochainGlobalForm`: the slice of the global form at `g` is the slice form at `g`.
- `formDeriv_cmHarrisCochainGlobalForm`: the exterior derivative of the global form of `c` is the
  global form of the Chevalley–Eilenberg differential of `c`. The proof applies
  `extDeriv_harrisCochainForm` slice by slice.

## The cochain map and the cohomology map

- `cmHarrisCochainFormAt_add`, `cmHarrisCochainFormAt_smul`: the slice form is linear in the
  cochain.
- `cmHarrisCochainSection D C χ U ρ hpos q` is the `ℂ`-linear map from relative `q`-cochains of
  `Forms ⊗ Wχ` to global sections of the sheaf of equivariant `q`-forms.
  `cmHarrisCochainSection_apply` unfolds it.
- `cmHarrisCochainSection_d`: the section map commutes with the differentials of the relative
  complex and of `sectionsComplex (cmHarrisFormComplex D C U hpos ρF)`.
- `cmHarrisCochainCohomologyMap D C χ U ρ hpos q` is the map on cohomology given by
  `relativeCohomologyToHomology` for the section maps. It sends the relative cohomology
  `(harrisUnitaryStabilizerPair (r + 1) I d).cohomology` of `Forms ⊗ Wχ` to
  `(sectionsComplex (cmHarrisFormComplex D C U hpos ρF)).homology q`.
