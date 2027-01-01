# Rational class permutations for an ordered Levi

Keep a measured Levi `L`, an ambient datum `m` with its class realization `C`, the source Levi coordinates `D` and an auxiliary Levi map `W` over the same nonarchimedean local field. At a common parameter `p` the lower and upper rows are `L.lower m W p` and `L.upper m W p`. The packet rows are obtained by the fixed row maps on the two sides.

`LeviRows.Transport` consists of two equivalences of indices together with rational conjugacy at every index.

* The source equivalence sends a Levi term to an ambient term whose representative is rationally twisted conjugate to the image under `D.chart.j` of the lower representative.
* The target equivalence sends a pair of indices to an ordered pair using the single auxiliary inclusion `W.up.chart.j`. The rational conjugations are in the ambient auxiliary group. The equivalence acts on the joint list. Its formula need not separate in the two arguments. Positions in lists are kept even when individual factor entries recur in many pairs.

`ClassTransportStatement` asserts existence of such data in characteristic zero under `LeviMatching.Forward D W.down m.N L.entry.m.N` and `L.entry.m.N.GaloisStable`. These assumptions concern the geometric norm relation and its Galois invariance. They place no scalar conditions on the rows. The class lists internal to each measured realization are given. The assertion supplies the comparison *between* the realizations, including when the source matching locus is empty.

The result specializes `LeviMatching.Forward.classes` on the source and `LeviCoordinates.corresponds_regular` on the target. Both compare the rational classes of geometric fibers, and `LeviCoordinates.Corresponds.equiv` compares arbitrary transversals. This supplies the two permutations used by `OrderedCuts.Restriction` before the comparison of quotient measures and normalized coefficients.
