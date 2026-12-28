# From a positive subgroup to a compact volume

For a torus \(T\) over a nonarchimedean local field, let \(T^+\)
be the subgroup whose successive \(p\)-power iterates tend to one,
where \(p\) is the residue characteristic. Write \(c(T)\) for its
index in the largest compact subgroup. This is `LieSumData.compactOrder`.

`compactUnit_of_positive` takes a topological group isomorphism
\(T(F)\simeq H\) and a Haar measure on \(H\) giving the corresponding
power limit set mass \(b>0\). Pull the measure back to \(T(F)\).
The power limit condition is invariant under the isomorphism, so the
relative index formula gives the common norm kernel volume \(c(T)b\).
Its image is compact and contains every compact subgroup of \(H\),
as one sees by pulling such a subgroup back along the isomorphism.
Dividing by \(c(T)b\) thus gives `RationalLie.CompactUnit`.

`LieEvaluation.volumeChartOfPositive` applies the calculation to the
stabilizers in two matched ordinary Lie rows. The torus identifications
are only needed on the left. The conjugation in each vertex chart
identifies the corresponding stabilizers, so the same torus works on
the right. If the positive masses are \(mb\) and \(nb\), the reference
volume in `VolumeChart` can be taken to be \(c(T)b\) for every pair.

This is a measure calculation for the comparisons of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§2.8, 4.4 and 5.3.
It leaves the positive masses as hypotheses and requires no good
reduction of the torus.
