# The contravariant Harris CM Betti cohomology on small levels

`cmHarrisBettiLevelCohomology` takes a level \(U\) to
`cmHarrisBettiCohomology D C ρ U i`. The map of a transporter
is `cmHarrisBettiPullback`. It applies ordinary topological
cohomology pullback to the actual complex right translation and to
`cmHarrisLocalSystemPushforwardMap` on the coefficient sheaf.

The composition of the presheaf coefficient maps is precomposition
with the composite of the two translations on the domain times
the finite-adelic group. Under `TopCat.Presheaf.pushforwardEq`, the
two preimages of an open set are identified by restriction along
their equality. The value of a composed coefficient map then
agrees with that of the composite transporter by
`cmHarrisComplexTransportLift_comp`. The universal property of
sheafification gives the same identity for the local systems.
The cohomology composition law now follows from
`cohomologyPushforwardMap_comp`.

A transporter endomorphism with ordinary element in the level
acts as the identity on the complex quotient by
`LevelSpace.translate_self`. It leaves section values invariant by
the right level equivariance with rational element \(1\).
After sheafification this gives the identity coefficient morphism
over the identity of the quotient, hence the identity on cohomology.
In particular `isLevelTrivial_cmHarrisBettiLevelCohomology` holds
on the small opposite levels.
