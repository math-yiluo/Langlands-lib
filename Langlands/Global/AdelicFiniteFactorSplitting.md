# Direct product splitting at a finite family of places

## Setting

Let `F` be a number field and `G` an affine group scheme over `F` (a group scheme over
`Spec F` whose underlying scheme is affine). Fix a finite set of distinct places of `F`,
given by an embedding `j : I ↪ Place F` of a finite index type `I`. Since `j` is
injective, no place is selected twice. The selected places can be archimedean or
nonarchimedean. Write `G(𝔸_F)` for the group of actual adelic points and `G(F_v)` for
the local point group at a place `v`. The complement `C` is the subgroup
`finiteFactorComplement` of the adelic points whose components at every selected place
`j a` are the identity.

## The splitting

`finiteFactorSplitting` is an isomorphism of topological groups

`(∏_{a ∈ I} G(F_{j a})) × C ≃ G(𝔸_F)`.

The forward map sends `(x, y)` to `insertFiniteFactors x · y`. Here
`insertFiniteFactors x` is the adelic point with component `x a` at `j a` and the
identity at every other place. The inverse sends `g` to the pair
`(projectFiniteFactors g, dropFiniteFactors g)`. The first entry is the tuple of
components of `g` at the selected places. The second entry is
`g · (insertFiniteFactors (projectFiniteFactors g))⁻¹`, which lies in `C`. The lemmas
`finiteFactorSplitting_apply` and `finiteFactorSplitting_symm_apply` record these two
formulas.

## Proof

At each place one of `insertFiniteFactors x` and `y ∈ C` has identity component:
`insertFiniteFactors x` away from the selected places and `y` at them. The placewise
formulas therefore show that the two factors commute, and adelic points are determined
by their components (`ext_atPlace`). Projection recovers `x` from
`insertFiniteFactors x · y`. Commutation then shows that deletion recovers `y`, and
`dropFiniteFactors_mul_insertFiniteFactors` shows that the inverse is a right inverse.
Commutation also gives the multiplicativity. Both maps are continuous because insertion,
projection and deletion are continuous homomorphisms, which the module
`AdelicFiniteFactors` constructs. If a place occurred more than once, every projected
tuple would have equal coordinates at those occurrences. This prevents surjectivity when
the local point group at that place has more than one element. Here `j` is injective.
