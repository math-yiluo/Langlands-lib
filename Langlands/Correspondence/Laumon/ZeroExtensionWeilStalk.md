# Stalks of an extension by zero outside the open

The module `Langlands.Correspondence.Laumon.ZeroExtensionWeilStalk`, namespace
`Langlands.Henniart.Laumon`, proves that the extension by zero `j_!K` of a complex along a
quasi-compact open immersion `j : U → X` has zero geometric stalks at the points of `X` with
finite residue field outside the image of `j`: first for Weil complexes of weil-conjectures, then
for the stalk dimensions `stalkDimension` and the signed stalk rank `r_z` (`stalkRank`) of
`Langlands.Correspondence.Laumon.EulerPoincare`, which are computed on the Weil realization. The
points with finite residue field are the elements of weil-conjectures' `X.finitePoints`; when `X`
is locally of finite type over a finite field, as in the application to curves, they are exactly
the closed points of `X`. In general they are closed, but a closed point need not have finite
residue field (the point of `Spec k(t)` is closed), and the general lemmas say nothing about such
points.

It imports `Langlands.MathlibBase`, `Langlands.Correspondence.Laumon.EulerPoincare`,
`Langlands.Correspondence.Laumon.WeilRealizationOperations` (for
`weilRealizationOpenImmersionIso`, the commutation of extension by zero with Weil realization)
and, from weil-conjectures, `WeilConjectures.WeilSheaf.StalkExtensionByZero` and
`WeilConjectures.WeilSheaf.StalkIso`.

## Contents

**Weil complexes.** Let `k₀` be a finite field, `l ≠ char k₀` a prime, and `j : U → X` a
quasi-compact open immersion of `k₀`-schemes over `Spec k₀`.

- `weilHomologySheafExtensionByZeroNatIso n`: the natural isomorphism
  `WeilComplex.extensionByZero j ⋙ WeilComplex.homologySheaf n ≅
  WeilComplex.homologySheaf n ⋙ WeilSheaf.extensionByZero j`, i.e. `𝓗ⁿ ∘ j_! ≅ j_! ∘ 𝓗ⁿ` for
  the exact functor `j_!`.
- `weilHomologySheafExtensionByZeroIso K n : 𝓗ⁿ(j_!K) ≅ j_!𝓗ⁿ(K)`, its component at a Weil
  complex `K`.
- `subsingleton_stalk_homologySheaf_extensionByZero`: the geometric stalk of `𝓗ⁿ(j_!K)` at a
  point `x ∈ X.finitePoints` (a point with finite residue field) outside the image of `j` is
  zero.
- `subsingleton_stalk_homologySheaf_derivedLowerShriek`: the same for the compactly supported
  direct image `Rj₀!K` (`WeilComplex.derivedLowerShriek`), when `X` is quasi-compact,
  quasi-separated and locally of finite type over `k₀`; the points concerned are then the closed
  points of `X` outside the open.

**Bounded constructible complexes.** Let `X` be separated, quasi-compact and locally of finite
type over a finite field `k` with `char k ≠ ℓ`, and `U` an open of `X`.

- `quasiCompact_openOverHom_left` (instance): the inclusion `U → X` is quasi-compact, as `X` is
  noetherian.
- `stalkDimension_openImmersionLowerShriek_eq_zero`: for a bounded constructible complex `K` on
  `U` and a point `z ∉ U` with finite residue field (`z ∈ X.finitePoints`, a closed point of `X`
  since `X` is of finite type over `k`), `dim (𝓗^i j_!K)_z̄ = 0` for every `i`, `j_!` being
  `boundedConstructibleOpenImmersionLowerShriek`.
- `stalkRank_openImmersionLowerShriek_eq_zero`: `r_z(j_!K) = 0` for such a point `z ∉ U`.

## Proofs

The cohomology sheaf functors of Weil complexes and of pro-étale Weil sheaves are related through
the fully faithful inclusion of Weil sheaves into pro-étale Weil sheaves, and Mathlib's
`Functor.mapDerivedCategoryHomologyFunctorIso` gives `𝓗ⁿ ∘ j_! ≅ j_! ∘ 𝓗ⁿ` for the exact
functor `ProEtaleWeilSheaf.extensionByZero`. The isomorphism is built at the level of functors
(`ObjectProperty.liftFullSubcategoryCompιIso` and the preimage under whiskering by the fully
faithful inclusion), and its components are bridged to the objects by `eqToIso` of
`Functor.comp_obj`; this keeps the kernel from unfolding the large functors involved.

The stalk of `j_!G` for a Weil sheaf `G` vanishes at the points with finite residue field
outside the image of `j` (weil-conjectures' `WeilSheaf.subsingleton_stalk_extensionByZero`, stated
for `X.finitePoints`), and an isomorphism of Weil
sheaves gives a linear equivalence of stalks (`WeilSheaf.stalkAtLinearEquivOfIso`); with
`weilHomologySheafExtensionByZeroIso` this gives the first vanishing. weil-conjectures'
`WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero` identifies `Rj₀!` with `j_!` for a
quasi-compact open immersion, which gives the second.

For a bounded constructible complex `K` on `U`, the Weil realization of `j_!K` is
`Rj₀!` of the Weil realization of `K` (`weilRealizationOpenImmersionIso`), so its cohomology
sheaves have zero stalks at `z ∉ U`; a zero space has `finrank` zero, so every term of the
signed sum defining `stalkRank` vanishes.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`, (2.2.1),
p. 155: `r_x(F) = dim F_x̄`, extended to complexes by additivity. The vanishing
`r_z(j_!F) = 0` for `z ∉ U` is this definition evaluated on `j_!F`, whose stalks vanish outside
`U`; Laumon does not write it out.
