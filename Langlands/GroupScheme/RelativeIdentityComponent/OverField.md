# Relative identity components over a field

The module `Langlands/GroupScheme/RelativeIdentityComponent/OverField.lean`
specializes the relative identity component of
`Langlands.GroupScheme.IsRelativeIdentityComponent` to a group scheme `G` over
`Spec k` for a field `k`. Over a field there is a single residue fibre, and
the relative identity component is the connected component of the identity
point, as for the classical identity component `G⁰` of a group scheme over a
field. The module is an internal derivation from the definitions of
`IsRelativeIdentityComponent` and `underlyingSet` in the Library and from
Mathlib's description of scheme fibres. All declarations are in the namespace
`Langlands.GroupScheme.RelativeIdentityComponent`.

## Declarations

- `fiberι_residueFiberPoint_apply`: the residue-fibre inclusion
  `G.X.hom.fiberι s` applied to the residue-fibre pullback of a test point
  `x : T ⟶ G.X` agrees with `x` applied to the corresponding point of `T`.
- `fiberι_identityPoint`: the residue-fibre inclusion sends the identity point
  of `residueFiber G s` to the identity point of `G`.
- `fiberHomeomorph G s`: over `Spec k`, the residue-fibre inclusion is a
  homeomorphism `(residueFiber G s).X.left ≃ₜ G.X.left` (the fibre over the
  only point of `Spec k` is all of `G`); `fiberHomeomorph_apply` evaluates it.
- `fiberι_image_identitySet`: the residue-fibre inclusion maps
  `IdentityComponent.identitySet (residueFiber G s)` onto the connected
  component of `IdentityComponent.identityPoint G`.
- `underlyingSet_eq_connectedComponent`: `underlyingSet G` (the union over the
  residue fibres of their identity components) is the connected component of
  the identity point.
- `factors_iff_range_subset_connectedComponent`: if
  `hi : IsRelativeIdentityComponent G i` for `i : H ⟶ G`, a test point
  `x : T ⟶ G.X` factors through `i` exactly when the image of `x.left` lies in
  the connected component of the identity point.
- `range_eq_connectedComponent`: under `hi`, the image of `i` is that
  connected component.
- `connectedSpace_of_isRelativeIdentityComponent`: under `hi`, the underlying
  space of `H` is connected.
- `isRelativeIdentityComponent_id`: under `hi`, `𝟙 H` exhibits `H` as its own
  relative identity component.

## Proofs

The homeomorphism `fiberHomeomorph` composes Mathlib's
`Scheme.Hom.fiberHomeo` (the fibre is homeomorphic to the preimage of `s`)
with the identification of that preimage with all of `G.X.left`, since
`Spec k` has one point. Homeomorphisms map connected components to connected
components; with `fiberι_identityPoint` this gives
`fiberι_image_identitySet`, and `underlyingSet_eq_connectedComponent` follows
from the definition of `underlyingSet`.
`factors_iff_range_subset_connectedComponent` rewrites the Library theorem
`factors_iff_range_subset` with this equality.

For `range_eq_connectedComponent`, the identity of `H` shows that the image of
`i` lies in the connected component. Conversely, a point `x` of the connected
component is the image of the canonical point
`Spec κ(x) ⟶ G` (`Scheme.fromSpecResidueField`), whose range is `{x}`; this
point factors through `i`, so `x` is in the image of `i`.

Since `i` is an open immersion, `H` is homeomorphic to its image, which is
connected; this gives `connectedSpace_of_isRelativeIdentityComponent`. For
`isRelativeIdentityComponent_id`, `𝟙 H` is an open immersion, every test point
of `H` factors through `𝟙 H`, and every test point of `H` lies in the relative
identity component of `H` because the underlying set of the relative identity
component of `H` is the connected component of its identity point, which is
all of `H`.
