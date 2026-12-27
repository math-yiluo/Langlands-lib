# Derived subgroups of central products with an open factor

Let `A` and `M` be closed subgroups of `K` over a field, embedded by `a` and
`m`. `CentralFactor a m` records a closed inclusion of `M` in `A` compatible
with these embeddings. It requires each point of `A` to be, fppf locally,
a product in `K` of a central point and a point from `M`. `ofLocalProduct`
constructs the data from containment of images and explicit local factors.

Suppose that `A` is connected reductive and `e` exhibits a connected
reductive group `E` as an open subgroup of `M`. Then a derived subgroup
`d` of `E` becomes a derived subgroup of `A` by composition. Hence the same
simply connected cover works in both groups. This extends the central
product argument of `Derived.CentralProduct` to the open subgroup and to
pointwise local factorizations inside a common ambient group.

* Every commutator in `A` belongs to `M`. Take local factorizations of both
  arguments over a common fppf refinement. The central terms cancel in the
  commutator by `commutator_mul_central`. Membership in the image of a
  monomorphism descends, and the embedding of `A` reflects equality.
* The open subgroup `E` is closed by `finiteTypeMonomorphism`. Indeed both
  groups are affine and of finite type, using the closed inclusion of `M`
  in `A`. Any homomorphism from a connected reductive group into `M` lands
  in `E`, since the inverse image of its clopen range contains the identity.
  `IdentityComponent.liftHom` gives the factorization through the open
  immersion.
* By `reductiveCentralDerivedProduct` choose a derived subgroup `W` of `A`.
  It lies in `M` by the commutator calculation and the minimality of the
  derived subgroup. By `derivedSubgroupSemisimple` it is semisimple, so it
  factors through `E` by connectedness. By `semisimplePerfect` it is its own
  derived subgroup, hence its map to `E` factors through `d` by functoriality.
  The reverse containment follows directly from functoriality for the map
  from `E` to `A`. This proves equality on all test schemes.
