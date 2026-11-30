# Transport of a principal Harris representative to an ordinary datum

At the level whose Hodge transport equals the principal congruence
subgroup for the marking modulus, the finite-datum comparison associates
an ordinary polarized marked datum to the normalized representative.
Given a polarized marked isomorphism from that datum to the pullback
of an ordinary family, `principalTransportedOrderAction` conjugates the
literal order action along the actual abelian isomorphism. The conjugation
is the ring equivalence
`Langlands.Renard.ProgeneratorTransport.endRingEquivOfIso` of the module
`Langlands.CategoryTheory.Renard.ProgeneratorChange`, which is defined for
an isomorphism in any preadditive category. It is applied here to the
actual endomorphism ring of the abelian scheme, whose preadditive
structure comes from `Langlands.AbelianScheme.Basic`. Its underlying map
sends an endomorphism to its conjugate by the isomorphism, so the
isomorphism intertwines each literal order endomorphism with its
transport, as `principalTransportedOrderAction_intertwines` states.

The normalized representative extends an original integral
representative with the same abelian scheme, polarization and chosen dual
data. The theorem `integralCMRepresentative_integralRosati` of
`HarrisTaylorCMOriginalActionLift` supplies the integral Rosati equations
of the original polarization on that representative. It reflects the
rational involution condition, because actual Hom groups inject into
the rationalized groups over the admissible base. The theorem
`integralCMRepresentative_rationalAction` of the same module identifies
the rational extension of the order action with the original rational
action. This module applies both theorems and does not reprove them.

Degree reflection identifies the original polarization with the
polarization of the ordinary datum. The polarized isomorphism therefore
gives the transported Rosati equations. This requires the original
polarization degree to have the uniform positive square index of the
quadrupled primitive polarization. Rational extension of the intertwined
order actions gives the same normalized determinant on the pullback.
The over-field equality keeps the same map to the CM field.

The marked isomorphism carries the normalized frame lifting condition
at the chosen point. Finite étale torsion and the given principal level
allow the marking comparison to transport it to every other geometric
point of the connected admissible test, as expressed by
`principalTransportedOrderAction_marked`.
