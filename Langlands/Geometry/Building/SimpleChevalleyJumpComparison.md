# Unitary jumps at the Chevalley point of a compatible pinning

Construction 6.1.17 of Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), pp. 205–206, gives the root-group depths of a
quasi-split Chevalley point. Construction 6.1.18, p. 206, uses the
trace-one correction in multipliable simple directions. Fact 6.5.1,
p. 230, gives the affine jump lattices after that adjustment.

`IntegerValuationBuildingData.HasUnitaryJumpSets` expresses those
lattices in terms of values at a given point and a trace-one correction.
It gives the extended and ordinary levels along an indivisible root
\(a\) and the ordinary levels along \(2a\). The correction is halved in
direction \(a\). The two field steps determine the doubled-root lattice.

`exists_unitaryChevalleyJumps_of_simpleRoot` proves this formula at the
Chevalley point of the given compatible pinning in any multipliable
indivisible direction that lifts to one of its simple roots. It
assumes `SplitRelativeRootGroupProductStatement` and
`AdjacentSimpleRootSpecialLinearStatement` for the unitary chart.
The proof takes a generic cocharacter making \(a\) simple and uses the
pinning built from this cocharacter on the same embedded torus. The
original lift of \(a\) is simple in both pinnings. The comparison of
Chevalley points gives a displacement in direction \(a\) that is an
integral multiple of the common upper field step. The roots in the
fiber share this step by Galois invariance.

The two lattices in direction \(a\) are invariant under this
displacement. In direction \(2a\), the displacement is twice that
multiple, which preserves both the full lattice and its odd-multiple
coset in the respective cases of the doubled-root formula. The proof
also returns the upper root in the fiber of \(a\) and its sum with
its partner, which lifts \(2a\).
