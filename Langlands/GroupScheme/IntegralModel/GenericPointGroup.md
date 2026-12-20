# The generic point comparison of an integral model as a group isomorphism

Lean module: `Langlands.GroupScheme.IntegralModel.GenericPointGroup`.

Let `R` be a domain with fraction field `K`, `M : IntegralModel R K G` and `L`
a `K`-algebra with a compatible `R`-algebra structure. The Library's
`IntegralModel.genericModelPointEquiv L` identifies the points of `G` with
values in `L` with the points of the model group `M.group` with values in `L`,
through `M.genericIso` and the pullback correspondence
`ringPointBaseChangeEquiv`. This module proves that it respects the group
structures and is natural.

## Declarations

- `forgetBaseChange H` reads a point of the base change of `H` along
  `C → D` with values in `A` as a point of `H`; `forgetBaseChange_mul`: it is
  multiplicative. It is the inverse of `ringPointBaseChangeEquiv`, which is the
  multiplicative `baseChangePointsEquiv` of the base-change adjunction followed
  by the identification `ringTestRestrictScalarsIso`.
- `genericProj P`: the first projection from the generic fibre of a group
  scheme `P` over `R`; `baseChange_map_genericProj`: naturality of this
  projection for homomorphisms.
- `genericPointMulEquiv M L`: the multiplicative equivalence from
  `G.affinePoints (CommAlgCat.of K L)` to `Lie.AffinePoints M.group L`.
  `genericPointMulEquiv_apply` identifies it with `genericModelPointEquiv`,
  and `genericPointMulEquiv_left` gives its underlying scheme morphism.
- `genericPointMulEquiv_naturality`: for a model homomorphism
  `φ : M.Hom N f` over `f : G ⟶ H`, the comparison of `N` applied to the image
  of a point under `f` is the comparison of `M` followed by `φ`. The proof uses
  the generic compatibility square of `φ` and `baseChange_map_genericProj`.
- `genericPointMulEquiv_affinePointMap`: the comparison commutes with
  extension of coefficients along a `K`-algebra map `L → L'`.
- `Lie.affineMap_comp_grpHom`: extension of coefficients commutes with
  homomorphisms of group schemes.
- `Lie.restrictionMap_surjective`: for a closed subgroup `c : C ⟶ H` of affine
  group schemes, the coordinate restriction `Lie.restrictionMap c` is
  surjective. Its spectrum is the closed immersion `c` up to the coordinate
  isomorphisms, and `CentralExtensionHopfSpec.surjective_of_isClosedImmersion`
  applies.
- `Lie.exists_comp_eq_of_affineMap`: let `c : C ⟶ H` be a closed subgroup of
  affine group schemes and `θ : A → B` an injective algebra map. If the image
  along `θ` of a point `y` of `H` with values in `A` factors through `C`, then
  `y` factors through `C`. The coordinate map of `y` kills the kernel of the
  surjection `Lie.restrictionMap c`, because its composite with the injective
  `θ` does, and so factors through `𝒪(C)`.

## Provenance

These are internal constructions from the Library's integral models, the
pullback point correspondences, the coordinate algebras of affine group
schemes and the spectrum criterion for closed immersions. No source theorem is
asserted.
