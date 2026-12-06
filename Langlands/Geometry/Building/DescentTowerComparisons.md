# Composition of the based comparisons in a descent tower

To compare the two paths in the opening square of Kaletha and Prasad,
*Bruhat–Tits Theory*, §7.11, one can compute upstairs on each apartment
point and then use the rational-point actions. `KPApartmentData.FollowsBasedIso`
records precisely these two computations. The chart formula transports the
full family of root values, and every building point is represented by a
rational point and an apartment point. Consequently comparisons compose and
are determined by their based isomorphisms.

`towerBaseChangeIso_descentSquare` compares the two ambient isomorphisms
over the common upper field by associativity of the base-change tower.
The map on tori is then determined by the ambient isomorphism and the
commuting inclusion squares.
