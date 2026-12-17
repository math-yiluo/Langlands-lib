# Applying the free quotient theorem to the split toral cover

`Langlands.Ngo.toralRegularTorsorGraph` proves `ToralRegularTorsorStatement`.
Use `weylOrderUnit` for finiteness of the group and `toralCoverFinite`
for finiteness of the toral algebra over its invariant subring. The symmetric algebra over
the field is a domain, and the inclusion of its invariant subring is faithful.
The discriminant is nonzero by the nonzerodivisor assertion in `toralDiscriminant`. The action
`toralInvariantAction` has exactly the stated fixed ring by
`toralInvariantAction_fixed`.

For each nonidentity element the difference ideal contains a root form by
`toralWeylFree`. It therefore contains the whole root product by
`rootDiscriminant_mem_of_root_mem`. These inputs give the finite, étale and
surjective assertions and the colimit of the translation graphs from
`Langlands.AlgebraicGeometry.AffineFreeLocus.freeLocus`.
The restricted map and graphs agree definitionally with `toralRegularCover`
and `toralRegularGraph`, including the order of the two projections.
