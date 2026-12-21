# Local Hecke bounds for the inducing Levi summand

`KPTraceCoverData.HasPowerHeckeBounds` applies `HasLocalHeckeBounds` to the
pullback of a norm-preserving action through the restricted product map in
`KPLeviFinitePowerProduct`. At finite places the local groups are the preimages
of the matrices with determinant an $n$th power. At the infinite places only
the central kernels remain. The first bound requires finite-dimensional algebras
of compressed operators at subgroups inside arbitrary identity neighborhoods.
The second requires finite-dimensional scalar compression at the distinguished
levels at all but finitely many places.

`finitePart_of_powerHecke` assumes continuity of orbits on the adelic
power group and a nontrivial Hilbert space. The pullback has continuous orbits
by `continuous_finitePowerMap`. The restricted product argument
`HasLocalHeckeBounds.exists_finite` gives a nonzero vector with finite cyclic
coefficients. As `finitePowerMap` is surjective, the same vector works for the
finite part by `HasFiniteCyclicCoefficients.of_surjective`.

`LeviSummand.HasBlockHeckeBounds` imposes this criterion via block transport
in each rank greater than one. Continuity follows from the continuous power
inclusion after transport and the continuous summand action. This proves
`finitePlaces_of_blockHecke`. Under Mezo's first assumption, the completion
identifications and the localized induction hypothesis for a shape with at
least two blocks, `KPLeviParameter.of_blockHecke` now follows from
`KPLeviParameter.of_finitePlaces`. This is an internal sufficient condition.
It assumes the local compression bounds and does not assert their existence.
