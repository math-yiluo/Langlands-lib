# Complexified Betti cohomology of the Harris CM double quotient by equivariant smooth forms

The module `Langlands.Shimura.PEL.HarrisTaylorCMDeRhamBetti` computes the complexified Betti
cohomology `ℂ ⊗[K] Hⁿ(Sh_U(ℂ), 𝒲)` of the single adelic double quotient
`Sh_U(ℂ) = cmHarrisComplexPoints D C U` by global equivariant smooth forms on the ball cover.
Here `𝒲` is the Library's Betti sheaf `cmHarrisLocalSystem D C ρ U` of a representation `ρ` of
`G_K` on a finite-dimensional `K`-vector space `W`, `K` is a number field with a `K`-algebra
structure on `ℂ`, and `Hⁿ(Sh_U(ℂ), 𝒲)` is `cmHarrisBettiCohomology D C ρ U n`. The double
quotient `G(ℚ) \ (X × G(𝔸_f)) / K_f` is one copy in the uniformization of Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed p. 92.
There the complex points of the PEL moduli scheme are a disjoint union of `#ker¹(ℚ, G)` copies of
it. The Library's indexed uniformization is `CMHarrisComplexUniformization.homeomorph`, which
this module does not use. All declarations are in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

## Coefficients

- `CoefficientIndex K W` and `coefficientBasis K W` are the index set and the chosen basis
  `Module.Free.chooseBasis K W` of `W`. `ScalarIndex K` and `scalarBasis K` are those of `ℂ`
  over `K`.
- `coefficientMatrixHom` sends a `K`-linear endomorphism of `W` to its matrix in the chosen
  basis, mapped to `ℂ` by `algebraMap K ℂ`, as a continuous linear endomorphism of
  `ι → ℂ` (`ι = CoefficientIndex K W`). It is a monoid homomorphism.
- `coefficientInclusion : W →ₗ[K] (ι → ℂ)` sends `w` to its coordinates mapped to `ℂ`
  (`coefficientInclusion_apply`). `coefficientMatrixHom_inclusion` says that the matrix of `f`
  applied to `coefficientInclusion w` is `coefficientInclusion (f w)`.
- `coefficientCoordinates K W : (ι → ℂ) ≃ₗ[K] (ScalarIndex K →₀ W)` is the `K`-linear
  isomorphism sending the `K`-basis `b_i • e_t` of `ι → ℂ` (`Basis.smulTower`) to
  `single i (w_t)`. `coefficientCoordinates_symm_single` says that its inverse sends
  `single i w` to `b_i • coefficientInclusion w`. Thus `ι → ℂ` with these coordinates is
  `ℂ ⊗[K] W`.

## The ball model of the Betti sheaf

The rest of the module assumes `hpos`: every real multiplier of
`HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished` is positive. As in
`HarrisTaylorCMDeRhamCover`, `Sh_U(ℂ)` is then the quotient of `Ball × G(𝔸_f)` by
`G(ℚ) × K_f`.

- `cmHarrisBallLocalSystem D C U ρ hpos` is the sheaf of `K`-vector spaces
  `LocallyConstantScalarDecomposition.sheafK` of the ball cover `cmHarrisBallProjection`. Its
  sections over `V` are the locally constant `W`-valued functions `f` on the preimage of `V` in
  `Ball × G(𝔸_f)` with `f ((γ, k) • x) = ρ(γ) (f x)`.
- `harrisBallDomainHomeomorph_apply_symm_domain` and `cmHarrisBallProjection_ballPoint` compute
  the inverse of the ball identification on `X = C.Domain`.
- `cmHarrisBallPoint` and `cmHarrisDomainPoint` are the mutually inverse continuous maps
  between the preimages of `V` in `X × G(𝔸_f)` and in `Ball × G(𝔸_f)`
  (`continuous_cmHarrisBallPoint`, `continuous_cmHarrisDomainPoint`).
- `cmHarrisBallToLocalSections` and `cmHarrisLocalSectionsToBall` transport sections by
  precomposition. The transformation laws correspond through `cmHarrisCover_actRel_iff` and
  `harrisBallDomainMap_smul`. The label `(γ, k)` of the ball cover corresponds to the pair
  `γ, k⁻¹` in the law of `cmHarrisLocalSections`, which is
  `f(γ x, γ g k) = ρ(γ) f(x, g)` for `k ∈ K_f`.
- `cmHarrisBallLocalSectionsEquiv` is the resulting `K`-linear isomorphism of sections, and
  `cmHarrisBallLocalSystemIso : cmHarrisBallLocalSystem D C U ρ hpos ≅ cmHarrisLocalSystem D C ρ U`
  is the isomorphism of sheaves. It composes the sectionwise isomorphisms with the Library
  isomorphism `cmHarrisLocalSystemPresheafIso` between `cmHarrisLocalSystem` and its presheaf
  of sections.

## Complex coefficients

Now `ℂ` is a `K`-algebra.

- `cmHarrisComplexCoefficientAction D ρ : G(ℚ) →* ((ι → ℂ) →L[ℂ] (ι → ℂ))` is
  `coefficientMatrixHom` applied to `cmHarrisRationalAction D ρ`. On `coefficientInclusion` it
  is `ρ` (`cmHarrisComplexCoefficientAction_inclusion`). It is the coefficient action `ρF` of
  `HarrisTaylorCMDeRhamCover`, with `Vc = ι → ℂ`.
- `sheafΛ_eq_cmHarrisLocallyConstantSheaf`: the sheaf
  `LocallyConstantScalarDecomposition.sheafΛ` of the ball cover with these coefficients is, by
  definition, `cmHarrisLocallyConstantSheaf D C U hpos ρF`.
- `cmHarrisBallAK` and `cmHarrisBallAΛ` are the transformations `ρ(γ)` and `ρF(γ)` attached to a
  label `(γ, k)`. `cmHarrisBall_ha` is their compatibility with `coefficientInclusion`.
  `cmHarrisBall_hcoord` is the equivariance of `coefficientCoordinates`, from
  `LocallyConstantScalarDecomposition.hcoord_of`.
- `cmHarrisBallInclusion : cmHarrisBallLocalSystem ⟶ res (cmHarrisLocallyConstantSheaf)` is
  `toSheafΛ` for `coefficientInclusion`, where `res` is restriction of scalars from `ℂ` to `K`.
- `cmHarrisBallDecomposition` is `LocallyConstantScalarDecomposition.decomposition` for
  `coefficientCoordinates`. It identifies the sheaf of locally finite `ScalarIndex K`-families
  of sections of `cmHarrisBallLocalSystem` with `res (cmHarrisLocallyConstantSheaf)`. Its
  hypotheses are the openness and surjectivity of `cmHarrisBallProjection` and the orbit
  property of its fibres (`cmHarrisBallProjection_orbit`).
- `singleNat_comp_cmHarrisBallDecomposition` is the compatibility of this decomposition with
  `cmHarrisBallInclusion` and the basis `scalarBasis K`.

## The main result

`cmHarrisComplexBettiDeRhamEquiv D C U ρ hpos hdiv n` is a `ℂ`-linear isomorphism

`ℂ ⊗[K] cmHarrisBettiCohomology D C ρ U n ≃ Hⁿ(Γ(Sh_U(ℂ), cmHarrisFormComplex D C U hpos ρF))`,

for `hdiv : ∀ a : A, a ≠ 0 → IsUnit a` (a division algebra) and every `n`. The target is the
degree-`n` cohomology of the complex of `ℂ`-vector spaces of global sections of the equivariant
de Rham complex, `CompactScalarExtensionMap.sectionsComplex`. The map is the base change of the
isomorphism of cohomology induced by `cmHarrisBallLocalSystemIso`, followed by
`CompactScalarExtensionMap.baseChangeEquiv`. Its inputs are:

- the resolution `cmHarrisFormResolution`, a quasi-isomorphism by
  `quasiIso_cmHarrisFormResolution`;
- the acyclicity of the form sheaves, `isZero_ordinaryCohomology_cmHarrisFormSheaf`;
- `cmHarrisBallInclusion`, `cmHarrisBallDecomposition` and
  `singleNat_comp_cmHarrisBallDecomposition`.

Compactness of `Sh_U(ℂ)` is `compactSpace_cmHarrisComplexPoints`, and the Hausdorff property is
`t2Space_cmHarrisComplexPoints` for a choice of compact component charts
(`cmHarrisCompactComponents`).

## Scope

The module assumes `hpos`. Under the rank alternative of the Harris setting it holds by
`harrisMultiplier_pos_of_rank`. The main result also assumes that `A` is a division algebra.
The module does not prove naturality of `cmHarrisComplexBettiDeRhamEquiv` for transporters
between levels. It also does not identify the global sections of `cmHarrisFormComplex` with
relative Lie algebra cochains. The coefficient space `ι → ℂ` and its `G(ℚ)`-action are built
from the chosen basis of `W`.

## Provenance

This is the de Rham theorem with coefficients in the local system attached to `W`, extended to
complex coefficients, on one copy of the double quotient. Here it is obtained by combining the Library's description of the Betti
sheaf (`cmHarrisLocalSystemPresheaf_isSheaf`, `cmHarrisLocalSystemPresheafIso`) with the
modules `HarrisTaylorCMDeRhamCover`, `LocallyConstantScalarDecomposition` and
`CompactScalarExtensionMap`.
