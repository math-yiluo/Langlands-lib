# Ordinary sheaf cohomology under a homeomorphism

For a homeomorphism `e : X ≅ Y` of topological spaces and a commutative ring
`R`, the Library equivalence
`Langlands.AlgebraicGeometry.Picard.UnitSheafPushforward.sheafPushforwardEquivalence`
identifies sheaves of `R`-modules on `X` and on `Y` by pushforward along
`e.hom` and along `e.inv`.

`ordinaryCohomologyIso e R n` identifies, naturally in the sheaf `F` on `X`,
the ordinary cohomology `H^n(X, F)`
(`TopologicalDerivedSections.ordinaryCohomology`, the right derived functors
of global sections) with `H^n(Y, e_* F)`. The preimage of the whole space is
the whole space, so global sections on `X` agree with global sections of the
pushforward. The pushforward is additive and, being an equivalence, exact
and preserves injective objects. The right-derived comparison
`DerivedComparison.rightDerivedCompIso` then identifies the derived functors.
