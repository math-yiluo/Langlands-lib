# Weil restriction along a finite separable field extension: properness and connectedness

This module proves that, for a finite separable field extension `L → L'`,
the glued Weil restriction `affineChartWeilRestriction L L' Y` of a smooth,
proper, geometrically connected `L'`-scheme `Y` is proper and connected.

The source is S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron models*,
Springer, 1990, §7.6 (registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`).
Proposition 5 (printed pp. 195–196, PDF pp. 202–203) proves properness for
étale `S' → S`. After an étale base change on `S` it reduces to the case
where `S'` is a disjoint union of copies of `S`, and there the Weil
restriction is the fibre product of the restrictions of the pieces. Weil
restriction commutes with base change on `S` (printed p. 192). This module
follows the same route with the base change `Spec Ω → Spec L` to an
algebraic closure `Ω` of `L`, where `Ω ⊗_L L'` splits as a finite product of
copies of `Ω`. Connectedness is derived in the same way and is not stated in
the book.

## The morphism property

`smoothProperGeometricallyConnected` is the morphism property
`@Smooth ⊓ @IsProper ⊓ @GeometricallyConnected` on schemes. The module
proves the following instances and lemmas for it:

- `smoothProperGeometricallyConnected_isStableUnderComposition`: composites
  are smooth and proper by Mathlib. They are geometrically connected by
  `GeometricallyConnected.comp`, which requires universal openness of both
  factors. Mathlib's `UniversallyOpen.of_flat` gives this for smooth
  morphisms, which are flat and locally of finite presentation.
- `smoothProperGeometricallyConnected_containsIdentities`: identities are
  smooth and proper. An identity is geometrically connected because each
  base change of it along a field point is an isomorphism onto the
  spectrum of a field, which is connected.
- `smoothProperGeometricallyConnected_isStableUnderBaseChange` and
  `smoothProperGeometricallyConnected_respectsIso`: from Mathlib's
  instances for each of the three properties.
- `smoothProperGeometricallyConnected_of_isLimit_fan`: if a limit fan of
  objects of `Over S` is indexed by a finite type in `Type u` and each
  factor has the property, so does its apex. For a binary product
  `X ⊗ Y`, the structure morphism is `pullback.fst X.hom Y.hom ≫ X.hom`, so
  `Langlands.GroupScheme.prop_tensor_hom` applies. The terminal object
  `𝟙 S` has the property because the identities do (Mathlib's
  `Over.closedUnderLimitsOfShape_discrete_empty`). Closure under binary
  products and the terminal object gives closure under finite products by
  `ObjectProperty.IsClosedUnderFiniteProducts.mk'`.
- `smoothProperGeometricallyConnected_of_iso`: the property transfers along
  an isomorphism in `Over S`.

## Base change to an algebraic closure

Let `L` and `L'` be fields in `Type u` with `L'` a finite separable
`L`-algebra, let `Ω = AlgebraicClosure L`, and let `Y` be a scheme over
`Spec L'` whose structure morphism is locally of finite type and separated.
Assume `hP : smoothProperGeometricallyConnected Y.hom` and that every finite
set of points of `Y` lies in an affine open (`hY`).

`smoothProperGeometricallyConnected_affineChartWeilRestriction_baseChange`
proves the property for the structure morphism of
`ringBaseChange L Ω (affineChartWeilRestriction L L' Y)`, the base change of
the Weil restriction to `Spec Ω`. Throughout, `Ω ⊗[L] L'` is an `L'`-algebra
through its right factor. The proof transfers the property along four
canonical isomorphisms, each already in the Library or in the module
`AffineChartWeilRestrictionSelf`.

1. `affineChartWeilRestrictionTensorBaseChangeIso L L' Ω Y hY` identifies
   the base change with `affineChartWeilRestriction Ω (Ω ⊗[L] L') Y₁`, where
   `Y₁ = ringBaseChange L' (Ω ⊗[L] L') Y`.
2. Separability makes `L'` formally étale over `L`
   (`Algebra.FormallyEtale.of_isSeparable`), hence `Ω ⊗[L] L'` formally
   étale over `Ω`. It is finite over `Ω`, hence Artinian with finitely many
   prime ideals; let `ι` be its prime spectrum. Since `Ω` is separably
   closed, `Algebra.FormallyEtale.equivPiOfIsSepClosed` gives an
   `Ω`-algebra isomorphism `e : Ω ⊗[L] L' ≃ₐ[Ω] (ι → Ω)`. Then
   `affineChartWeilRestrictionCoefficientIso` identifies the scheme of
   step 1 with `affineChartWeilRestriction Ω (ι → Ω) Y₂`, where `Y₂` is
   `Y₁` transported along `Spec e` (`weilCoefficientTarget`).
3. `affineChartWeilRestrictionProductFanIsLimit` exhibits this scheme as
   the product over `ι` of the Weil restrictions
   `affineChartWeilRestriction Ω Ω Z_i`. Here
   `Z_i = finiteProductFactorScheme (fun _ => Ω) Y₂ i` is the pullback of
   `Y₂` along the `i`-th factor `Spec Ω → Spec (ι → Ω)`.
4. `affineChartWeilRestrictionSelfIso Ω Z_i` identifies each factor with
   `Z_i`.

Each of `Y₁`, `Y₂` and `Z_i` is a base change of the previous scheme, so its
structure morphism is the second projection of a pullback and has the
property, by stability under base change. It is also locally of finite type
and separated. Each satisfies the finite-set affine-neighborhood condition by
`hasFiniteAffineNeighborhoods_ringBaseChange`,
`hasFiniteAffineNeighborhoods_weilCoefficientTarget` and
`hasFiniteAffineNeighborhoods_finiteProductFactor`. Steps 4, 3, 2 and 1 then
give the property for the base change of the Weil restriction.

## Descent to `L`

- `specAlgebraMap_algebraicClosure_fpqc`: `Spec Ω → Spec L` is surjective,
  flat and quasi-compact. The first two hold because `Ω` is a nonzero free,
  hence faithfully flat, `L`-module (`flat_and_surjective_SpecMap_iff`). The
  third holds because the morphism is between affine schemes.
- `affineChartWeilRestriction_isProper`: the Weil restriction is proper.
  It is separated (`affineChartWeilRestriction_isSeparated`) and locally of
  finite type (`affineChartWeilRestriction_locallyOfFiniteType`). It is
  universally closed because its base change to `Ω` is, and universal
  closedness descends along surjective flat quasi-compact morphisms
  (Mathlib's
  `descendsAlong_universallyClosed_surjective_inf_flat_inf_quasicompact`).
- `affineChartWeilRestriction_connectedSpace`: the underlying space of the
  Weil restriction is connected. Its base change to `Ω` is geometrically
  connected over the one-point space `Spec Ω`, hence connected
  (`GeometricallyConnected.connectedSpace_of_subsingleton`). The first
  projection from that base change is surjective, being a base change of
  the surjection `Spec Ω → Spec L`, so its image, the whole Weil
  restriction, is connected.

Geometric connectedness of the Weil restriction over `L` is not stated in
this module. It already follows from the geometric connectedness of the
base change to `Ω`, by descent along the surjective base change
(`Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_baseChange`).
The module `FiniteSeparableWeilRestrictionProof` takes a different route
for an abelian scheme: it combines `affineChartWeilRestriction_connectedSpace`
with the rational unit section and applies
`Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_section`.
