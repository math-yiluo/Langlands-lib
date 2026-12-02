# Sections away from the nodes

`nodeSection` is the composite of the first rational branch section of a
node with its normalization map. A branch section of the separated
component curve is a closed immersion, and the normalization map is
finite and therefore closed. The node points are thus a finite set of
closed points, and `nodeFree` is their open complement. On an open in
`nodeFree` the branch conditions of `NodalNormalization.exists_app_eq`
are vacuous. Together with `NodalNormalization.injective_app` this
identifies sections there with the product of sections on the component
preimages. [Nodal normalization and its equalizer](../NodalNormalization.md)

To transport this comparison to a base change, the proof first obtains
local isomorphisms of schemes. Lift the standard coordinate idempotents of
the product of section rings to `nodeFree`. They sum to `1` and their
pairwise products for distinct indices are `0`, so their basic opens
cover `nodeFree` disjointly. On the piece for `i`, the preimages in all
other components are empty. Consequently the section comparison on any
open inside that piece is an isomorphism with the section ring on its
preimage in `C i`. Applying the affine criterion over affine opens in the
piece proves that the restricted finite morphism from `C i` is an
isomorphism.

These restricted isomorphisms persist by pullback to `X ×_k T`. For any
open `W` inside `baseChangeNodeFree D T`, intersect `W` with the pulled-back
pieces to obtain a disjoint cover of `W`. The intersection indexed by `i`
has the same preimage as `W` in `C i ×_k T`. The isomorphism on each
intersection identifies its sections with the corresponding component
sections. The sheaf gluing and uniqueness axioms give the product bijection
`bijective_app_baseChange`.

The lemma `sectionBaseChange_apply_of_fst_eq` also gives the pointwise
description of a rational section after base change. Given a point of
`X ×_k T` projecting to the rational point in `X`, the pullback square
gives a preimage on the base-changed section. Its parameter in `T` is the
second projection of the given point.
