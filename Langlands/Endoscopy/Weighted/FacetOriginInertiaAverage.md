# Averaging over tame inertia

`OriginFibre.TameParameters.exists_inertia_fixed` adapts the compactness
and first-order averaging argument of `FacetOriginAverage` to a set \(U\)
stable under an open subgroup \(E\) containing inertia \(I\). Given tame
parameters on \(U\), it produces a point of \(U\) fixed by \(I\).
This is the form of averaging needed for a shifted reduction fibre over
a geometric point fixed by the grading automorphism.

Let \(G\) be the absolute Galois group and \(P\) the open normal subgroup
on which the coordinates are equivariant. Put \(J=P\cap E\). The
\(J\)-fixed part of \(U\) corresponds bijectively to the \(J\)-fixed
part of the open unit polydisc. Indeed, equivariance gives one direction,
and stability of \(U\) under \(J\) and injectivity of the coordinates
give the other. Each coordinate lies in the maximal ideal of the
integers of a finite extension. `isCompact_fixedPolydisc` gives compactness
of this slice.

Choose representatives in \(I\) for its finite image \(Q\) in \(G/P\).
On the compact slice minimize the largest coordinate displacement by
these representatives. `TameParameters.least_displacement` uses the bound on
coordinate differences to obtain continuity of each translate. The
maximum is expressed by the sup norm of a tuple of coordinate vectors.
All representatives preserve the slice since \(I\subseteq E\) and
\(P\) is normal. Elements of \(I\) with the same image in \(Q\) act
identically on the slice since \(I\cap P\subseteq J\).

Suppose the minimum is \(c>0\), attained at \(x\). The order of \(Q\)
is prime to the residue characteristic by `TameFrame.not_dvd_card_inertia_map`.
Its reciprocal is integral and fixed by every automorphism. Take the
coordinate average over the translates of \(x\) with that constant
weight. It still belongs to the fixed polydisc, and the ultrametric
inequality places it within distance \(c\) of \(x\). Each inertia
representative permutes the translates by left multiplication on \(Q\).
Thus the average of the translated coordinates agrees with the original
average. The first-order error estimate `TameParameters.improve` makes
every displacement of the new point strictly smaller than \(c\).
This contradicts minimality. With minimum zero all representatives fix
the minimizer, hence all of inertia fixes it.
