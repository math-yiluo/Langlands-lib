# Restriction of scalars on specialization cone triangles

For maps `i : S ⟶ T` and `j : G ⟶ T` of schemes, take the cone of
the unit of pro-étale pullback and pushforward along `j`, followed
by pullback along `i`. For a map `a : Λ ⟶ Λ'` of commutative
condensed coefficient rings, `specializationConeRestriction`
compares the restriction of the cone over `Λ'` on `S` with the cone
over `Λ` of the restricted input on `T`. It applies
`derivedConeTriangleExchangeWithUnit` to the degreewise
restriction-of-scalars square. On the first vertex the square uses
`comapUpperStarIso` for `i`. On the second vertex it pastes that
comparison with `comapLowerStarIso` and `comapUpperStarIso` for
`j`. The unit identity for mates proves that the square commutes.

The two derived projections compare the first and second vertices
after their identifications with derived pullback and the
push-pull composite. The second-vertex formula assumes `j` is
weakly étale, so its pullback preserves K-injective complexes.
`restrictionUpperStarIso` is the pullback comparison calculated by
`exactSquareTransport`. The derived comparison of pushforward and
restriction of scalars is `derivedLowerStarRestrictionIso`. Its
formula on complexes and the pullback formula give the
second-vertex computation by pasting.

For weakly étale `j`, both vertex maps are isomorphisms. Restriction
of scalars is exact and its induced functor on derived categories
is triangulated, so both cone triangles are distinguished.
The third component is therefore an isomorphism as well.
`specializationConeRestrictionIso` packages the natural
isomorphism of triangles.
