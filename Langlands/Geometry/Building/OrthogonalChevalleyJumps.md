# Chevalley jumps in a nonmultipliable simple direction

For a quasi-split group over a field with a surjective Henselian integer
valuation, Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 6.1.17, pp. 205–206, constructs the relative root valuation.
Construction 6.1.21, pp. 207–208, gives its descent from the split valuation.
Fact 6.5.1(1), p. 230, identifies both jump sets for a type R1 root
with the prolonged value group of its root field. The theorems below
apply to an indivisible root with no double and with a simple lift in
the pinning. Construction 6.1.18 makes the adjustment zero in that
simple direction.

`RootFieldCoordinatesOn.congrInclusion` transports a root-field chart
along an equality of split-torus inclusions. The root field, its
character and the ambient rational points of the chart are preserved.

`rootFieldChevalleyFiberJumps` uses the nonmultipliable simple fiber over
a finite Galois splitting field. Under the split relative root-group
product hypothesis the fiber gives an algebraic \(\mathrm{SL}_2\) chart
over the fixed field of an absolute root stabilizer. Each pinned Weyl
matrix fixes the split Chevalley origin. Orthogonality puts the entire
Weyl product in the origin stabilizer, and scalar extension identifies
this product with the Weyl point of the relative chart. The fixed-point
depth formula identifies its positive root coordinate with the
prolonged field valuation. The affine-root criterion then gives the
same value lattice for the ordinary and extended levels.

`rootFieldChevalleyJumps_of_simpleRoot` compares this fiber pinning with
the supplied compatible pinning. An absolute simple root shared by the
two pinnings gives a translation whose component in the common relative
direction belongs to the root-field value lattice. The supplied simple
lift and the chosen root of the fiber are Galois conjugate, so they have
the same value step. Shifting by an integer multiple of that step
preserves lattice membership and gives both formulas at the supplied
Chevalley point.
