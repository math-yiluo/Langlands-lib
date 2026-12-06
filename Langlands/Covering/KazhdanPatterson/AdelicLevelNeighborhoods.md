# Neighbourhoods of the identity in the adelic cover

This module describes the neighbourhoods of the identity of the adelic cover
`D.cocycle.Extension`, with the quotient topology `D.adelicTopology` of
`AdelicTopology.lean`, through the lifted levels `D.liftedLevel v`. It then
draws the consequence for functions of finite level on the adelic cover of
`GL_r` with the tame levels of a number field.

## The lifted levels away from a set of places

For a set `S` of places, `levelFamiliesAway S` is the subgroup of
`D.RestrictedLocalCovers` of the families `x` with `x v ∈ D.liftedLevel v` at
every place `v` and `x v = 1` at the places `v ∈ S`. Its image
`liftedLevelAway S` under `D.coverMap` is the lift to the adelic cover of the
product of the levels `K_v` over the places `v ∉ S`.
`mem_levelFamiliesAway_iff` and `mem_liftedLevelAway_iff` unfold the
membership conditions.

## General restricted products of local covers

- `exists_finset_forall_mem_of_mem_nhds_one`: every neighbourhood `U` of the
  identity of the restricted product `D.RestrictedLocalCovers` contains every
  family `x` with `x v ∈ D.liftedLevel v` for all places `v` and `x v = 1` for
  `v` in some finite set `S` that depends only on `U`.
- `continuous_coverMap`: the map `D.coverMap` from the restricted product to the
  adelic cover is continuous for `D.adelicTopology` (index type nonempty).
- `exists_finset_coverMap_mem_of_mem_nhds_one`: the same statement for a
  neighbourhood of the identity of the adelic cover and the images
  `D.coverMap x`.
- `exists_finset_liftedLevelAway_subset_of_mem_nhds_one`: every neighbourhood of
  the identity of the adelic cover contains `liftedLevelAway S` for some finite
  set `S` of places.

The proof of the first statement restricts to the product `∏_v D.liftedLevel v`.
Its structure map into the restricted product
(`RestrictedProduct.structureMap`) is an embedding
(`RestrictedProduct.isEmbedding_structureMap`), hence continuous, and the
identity family lies over the identity. The preimage of `U` is therefore a
neighbourhood of the identity in the product topology of `∏_v D.liftedLevel v`.
By `nhds_pi` and `Filter.mem_pi`, it contains a box that restricts only the
coordinates in a finite set `S`. A family that is the identity on `S`
lies in that box. The third statement follows from the first and the second, and the fourth
restates the third.
The second holds because `D.adelicTopology` is induced, through
`D.quotientCoverEquiv`, from the quotient by the kernel of `D.coverMap`, and
the quotient map is continuous.

## The tame levels of a number field

Here `D` has the tame levels
`adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces n) r`
of `KPNumberFieldAdelicCover.lean`. These are the groups `GL_r(O_v)` at the
finite places prime to `n` and trivial at the other places, in particular at
every infinite place.

- `infinite_kpNumberFieldAdelicProjection_coverMap`: if `x v ∈ D.liftedLevel v`
  for every place `v`, the image of `D.coverMap x` under
  `kpNumberFieldAdelicProjection D` has trivial archimedean component
  `AdelicGL.infinite`. At an infinite place the level is trivial, so the
  component of `x` there is `1`. The entries of the archimedean component are
  read off through `kpNumberFieldAdelicLinearHomeomorph_apply`, and the
  infinite part of `kpNumberFieldAdeleEquiv` takes the components at the
  infinite places.
- `exists_finset_forall_mul_coverMap_eq_of_hasFiniteLevel`: let `φ` be a
  function on the adelic cover of finite level
  (`GenuineAutomorphic.HasFiniteLevel` for `kpNumberFieldAdelicProjection D` and
  `D.adelicTopology`). Then there is a finite set `S` of places such that
  `φ (e * D.coverMap x) = φ e` for all `e` and all families `x` that lie in the
  lifted levels at every place and are trivial on `S`. The condition of
  finite level gives a neighbourhood of the identity on whose elements with
  trivial archimedean component `φ` is right invariant. The previous two
  statements supply `S` and the trivial archimedean component.
- `exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel` restates
  this: `φ` is right invariant under `liftedLevelAway S` for some finite set `S`.

In the setting of Kazhdan and Patterson, *Metaplectic forms*, §0.2 and §II.1,
this says that a function of finite level is right invariant under the lift of
`∏_{v ∉ S} K_v` for a suitable finite set `S`, where `K_v` is the level at `v`.
The module is derived: it combines the quotient topology of
`AdelicTopology.lean` with the definition of finite level
`GenuineAutomorphic.HasFiniteLevel`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
