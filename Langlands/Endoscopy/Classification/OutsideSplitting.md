# Two splittings of the adelic measure

Let $X$ be a Hecke stage for an affine group scheme of finite type over a
number field. At finitely many distinct places $j(i)$, identify the local
point groups with the open identity subgroups of second countable local
groups $H_i$ by topological group isomorphisms.

`OutsideSplittingStatement` gives the following coordinates.

* On the adelic group, the first coordinates are the specified local
  projections. The other coordinate drops those factors, so is trivial on
  each individual local inclusion.
* On the subgroup trivial at a disjoint finite family of places, the same
  projections and deletion give coordinates with remaining factor the
  intersection of the two complementary subgroups. Here any given Haar
  measure on the initial subgroup can be used.

In each case the coordinates form a multiplicative measurable embedding
into the product of the full local groups and the remaining factor. The
pushforward measure is the product of the given local Haar measures
restricted to the identity subgroups and a Haar measure on the remaining
factor. Thus there is no change of normalization of the local tests.

`OutsideCoordinates.adelic` builds the tensor of `IdentityTensor` from
such coordinates with identity-valued projections, an admissible space of
roots with a chosen root, and membership of the resulting products with
its convolution square in the global test space.

These are measure and coordinate constructions for the product tests
used in Arthur, §7.4, (7.4.7)–(7.4.16) and Mok, §8.4, (8.4.1)–(8.4.10).
The local point identifications and global test membership remain inputs.
