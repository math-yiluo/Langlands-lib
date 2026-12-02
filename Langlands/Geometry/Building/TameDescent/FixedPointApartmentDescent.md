# Descent of the apartment formula for the fixed-point map

`fixedPointApartmentDescent` proves `FixedPointApartmentDescentStatement`.
It starts with an equivariant map between the local buildings whose lift
to the maximal unramified extension has the fixed-point apartment formula.
It proves that each translated source apartment has an affine map into a
translated target apartment. The target chart torus contains the image of
the source chart torus, and the linear part is induced by their map on real
cocharacters.

The proof first treats the identity source chart. Fix a point \(x_0\) in
that apartment. The unramified apartment comparison for the source and the
upper apartment formula put the lift of its image in an upper target
chart. The two chart torus maps give a factorization of the base-changed
source torus through that upper chart torus. The lemma
`isFixedByUnramifiedTorusUnits_translatedApartmentMap` transports unit
fixation from the reference chart to this translated chart by conjugation.
The source torus's unramified unit subgroup fixes the lifted point.
Apply `KPBuildingDatum.exists_apartment_of_unitFixed_splitTorus` to choose
a local target chart through the image of \(x_0\) and a factorization of
the source torus through its maximal split torus.

Parametrize both local charts on the real cocharacter space of the
source torus, using \(x_0\) and its target chart coordinate as origins.
The target parametrization uses the linear map on cocharacters followed by
the quotient by the root annihilator. Consider the set of parameters where
the two building maps agree. It contains zero, and equivariance for
cocharacters evaluated at a uniformizer makes it stable under lattice
translations. The unramified apartment comparisons express the equality
in the upper target building as agreement of two affine chart paths.
`KPApartmentData.smul_apartmentMap_lineMap_of_two_eq` makes the agreement
persist along the segment between any two parameters in the set. The
lemma `mem_of_latticeTranslate_of_segment` then gives agreement everywhere.
It obtains real multiples of each pure tensor by interpolating between
consecutive integral multiples, then adds pure tensors by tensor induction.

Injectivity of the local target apartment map shows that the cocharacter
map sends the source root annihilator into the target root annihilator.
The induced map of quotients is the linear part of the desired affine map.
Equivariance gives the formula on a source chart translated by \(g\) by
multiplying the target chart translate by the image of \(g\).

This proves the toral descent conclusion of the lemma in Prasad–Yu,
*On finite group actions on reductive groups and buildings*, §1.9.3
(printed p. 556), using the supplied reduced buildings. The local chart
selection uses the building and integral model comparisons in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Axioms 4.1.20 and 4.1.27. The lattice-translation step uses the
cocharacter action on apartments as in Proposition 9.7.2(1) and
the proof of Proposition 14.4.1 (printed pp. 369 and 498–499).
