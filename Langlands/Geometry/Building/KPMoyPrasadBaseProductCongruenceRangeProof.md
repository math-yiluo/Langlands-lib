# Descent of product equivariance in the congruence range

`ParahoricBuildingData.moyPrasadEquivariantAt_of_productInLift` takes the
two product witnesses in the chosen unramified apartment lift. It applies
the commutation hypothesis there and passes the two compatibility squares
to `ParahoricBuildingData.moyPrasadEquivariantAt_of_unramified`. That lemma
descends the group and Lie lattice transports together with the equality
in the Lie quotient.

`UnramifiedMoyPrasadProductCongruenceRangeStatement.base` uses
`MoyPrasadUnramifiedLiftTransportStatement` with the chosen lift on each
side. It applies unramified congruence-range equivariance to the two
lifted witnesses at the transported points and descends the resulting
square. This is the scalar extension and descent step in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §13.5, proof of
Theorem 13.5.1(2), printed pp. 475–476 (PDF pp. 506–507).

`baseMoyPrasadProductCongruenceRange` applies that descent to
`unramifiedMoyPrasadProductCongruenceRange` and proves
`BaseMoyPrasadProductCongruenceRangeStatement` at universe `u`.
