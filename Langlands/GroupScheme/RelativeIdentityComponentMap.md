# Homomorphisms of group schemes preserve relative identity components

The module `Langlands.GroupScheme.RelativeIdentityComponentMap` proves that a homomorphism of
group schemes maps the relative identity component of the source into that of the target,
for the all-test criterion `GroupScheme.InRelativeIdentityComponent` (the fibre-image
condition of SGA 3, VI_B, Définition 3.1) and the representation predicate
`GroupScheme.IsRelativeIdentityComponent`.

## Contents

- `IdentityComponent.image_identitySet_subset`: for a homomorphism `F : G ⟶ G'` of group
  schemes over a field `k`, the underlying map of `F` sends `IdentityComponent.identitySet G`,
  the connected component of the identity point, into `IdentityComponent.identitySet G'`. The
  image of a connected set under the continuous map `F` is connected, and it contains the
  identity point of `G'` because `F` preserves the unit section (`IsMonHom.one_hom`).
- `InRelativeIdentityComponent.comp`: over an arbitrary base scheme `S`, if a point
  `x : T ⟶ G.X` satisfies `InRelativeIdentityComponent G x`, then
  `InRelativeIdentityComponent G' (x ≫ F.hom.hom)` for every homomorphism `F : G ⟶ G'`. In the
  residue fibre over a point `s` of `S`, the image of `x ≫ F` is the image of the image of `x`
  under the residue fibre of `F`, a homomorphism of group schemes over the residue field, so
  the previous lemma applies.
- `IsRelativeIdentityComponent.exists_comp_eq`: if `i : H ⟶ G` and `i' : H' ⟶ G'` are relative
  identity components and `F : G ⟶ G'` is a homomorphism, there is a homomorphism
  `φ : H ⟶ H'` with `φ ≫ i' = i ≫ F`. The point `i` lies in the relative identity component of
  `G` (it factors through `i`), so by the previous lemma `i ≫ F` lies in that of `G'`, and the
  factorization criterion `factors_iff` of `i'` gives a factorization of `i ≫ F` through `i'`.
  Hence the range of `i ≫ F` lies in the range of the open immersion `i'`, and
  `IdentityComponent.liftHom` lifts `i ≫ F` through `i'` as a homomorphism of group schemes.

## Mathematical origin

These are standard facts about identity components (SGA 3, VI_B, 3): a homomorphism of group
schemes maps the connected component of the identity of each fibre into the connected
component of the identity of the corresponding fibre of the target, since it is continuous
and preserves the identity. Therefore it factors through any open subgroup that represents
the relative identity component.
