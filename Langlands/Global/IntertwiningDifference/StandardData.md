# Ranges of radicals of standard parabolics

Here `k` is a field and `G` a group scheme over `k`.

- `isRepresentedBy_range_of_isClosedImmersion`: a homomorphism `p : P → G` of group schemes whose
  underlying morphism is a closed immersion represents its own image subgroup functor:
  `(SubgroupFunctor.range p).IsRepresentedBy p`.
- `range_radical_eq_standardUnipotent`: let `G` be affine over `k` and connected reductive, let
  `i : T → G` be a maximal split torus, `ν` a generic cocharacter (`IsGenericCocharacter i ν`) and
  `J ⊆ simpleRelativeRoots i ν`. Let `p : P → G` be a closed immersion with image
  `standardParabolic i ν J`, let `l : M → P` be a rational Levi subgroup such that the image of
  `l ≫ p` is `standardLevi i ν J`, and let `iU : U → P` be a geometric unipotent radical
  (`LeviSubgroup.IsGeometricUnipotentRadical iU`). Then the image of `iU ≫ p` is
  `standardUnipotent i ν J`.

## Proof

The first holds because a closed immersion is a monomorphism. For the second, the Library theorem
`standardCocharacter` gives a standard cocharacter `ζ` for `J` and identifies
`standardParabolic i ν J`, `standardLevi i ν J` and `standardUnipotent i ν J` with the dynamic
parabolic, centralizer and unipotent subgroup functors of `ζ ≫ i`. Thus `p` represents the dynamic
parabolic and `l ≫ p` the dynamic centralizer of `ζ ≫ i`, and `M` is connected reductive. Under
these conditions `Dynamic.range_comp_radical_eq_unipotent_of_reductive_centralizer` states that
the image of a geometric unipotent radical is the dynamic unipotent subgroup functor.
