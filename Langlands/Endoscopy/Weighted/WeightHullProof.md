# Arthur's weight and the projected convex hull

`Langlands.Endoscopy.Weighted.weightHull` proves `WeightHullStatement`.
Write \(Y_P=-H_P\), \(V=\mathrm{relativeSpace}(R,a)\), \(y_P=\operatorname{pr}_V Y_P\)
and \(K=\operatorname{conv}\{y_P\}\). The proof derives the volume formula
from the Library's Fourier identity `GMFamily.integral_cM_exp_eq_orthants`
and the smooth extension `GMFamily.smoothExtension`.

## Supporting inequalities

Fix a regular point \(w\) in a chamber \(P\). If \(Q\ne P\), some simple
root \(v\) of \(Q\) is negative at \(w\). Otherwise all roots in \(Q\) would
be nonnegative there, forcing \(P\subseteq Q\) and equality. Cross the wall
of \(v\) to \(Q'\), using `exists_adjacentAlong`. Every root in \(P\cap Q\)
stays in \(Q'\), since its restriction cannot be proportional to \(v\).
A root in \(Q'\) restricting to \(-v\) belongs to \(P\setminus Q\).
Thus \(\#(P\setminus Q')<\#(P\setminus Q)\).

In `vertex_max`, induction on this number gives \(\ell(Y_Q)\le\ell(Y_P)\)
for every linear form nonnegative on the simple roots of \(P\). Indeed,
\(-v\) is a sum of those roots and \(Y_Q-Y_{Q'}=r v\) with \(r\ge0\).
Take the form to be projection followed by a coordinate in the basis
`chamberBasis` of \(V\) given by the simple roots of \(P\). Convexity
then gives `coord_nonneg`. For every \(z\in K\), all coordinates of
\(y_P-z\) in this basis are nonnegative.

## Signed cones

For \(\xi\in V\) off the root walls, put \(d_v=-\langle\xi,v\rangle\).
The cone for \(P\) consists of the points
\[
 z=y_P-\sum_{v\in\Delta_P} X_v v,\qquad d_v X_v>0\quad(v\in\Delta_P).
\]
Let \(S_\xi\) be the sum of the cone indicators weighted by
\(\prod_{v\in\Delta_P}\operatorname{sgn}(d_v)\).
For a Schwartz function \(u\) let
\(Fu(z)=\int_V u(x)e^{i\langle x,z\rangle}\,dx\) (`phaseFourier`).
Write \(C\) for `cM` of the family \(e^{i\Lambda(Y_P)}\), which satisfies
the wall relations by `isFamily_exp_of_orthogonal`. In `integral_signed`
the orthant formula becomes
\[
 \int_V C(\Lambda_x)u(x)\,dx=\int_V S_\xi(z)Fu(z)\,dz,
 \qquad \Lambda_x(h)=\langle x,h\rangle.
\]
The change of variables in `integral_cone` uses `integral_eq_gramVolume_mul`.
The Gram factor is precisely the one in the orthant formula because the
basis vectors have the same inner products in \(V\) and in \(E\).

The left side is independent of \(\xi\). The transform \(F\) is onto
Schwartz space by Fourier inversion and the scaling \(z\mapsto-z/(2\pi)\).
Consequently any two such locally integrable signed sums agree almost
everywhere, by testing against smooth compactly supported functions.
`integral_body` uses this independence in `signed_eq_indicator` as follows.

* For almost every \(z\), no coordinate of any \(y_P-z\) vanishes, since
  each exceptional set is a translate of a proper hyperplane. When such a
  \(z\) belongs to \(K\), all these coordinates are positive. Only the
  chamber of \(-\xi\) contributes, with sign one.
* For \(z\notin K\), strict separation from the compact convex set gives a
  nonempty open set of directions \(\eta\) with
  \(\langle\eta,z\rangle<\langle\eta,y_P\rangle\) for all \(P\).
  Every cone for \(\eta\) lies on the other side of the corresponding
  hyperplane, so \(S_\eta(z)=0\). Choose \(\eta\) from a fixed countable
  dense set of regular directions. The almost everywhere equalities for
  these directions hold simultaneously outside a single null set.

Thus \(S_\xi=1_K\) almost everywhere. The proof allows zero edge lengths
and lower-dimensional hulls. In relative dimension zero the coordinate
conditions are vacuous and the product of signs is one.

## The regular limit

The smooth extension on the full dual agrees with \(C\) wherever every
`theta` is nonzero. Almost every \(x\in V\) gives such a \(\Lambda_x\)
by `ae_offWalls` and `theta_ne_zero_of_offWalls`. This also places zero in
the closure of `weightRegular`, so the regular limit is the extension's
value at zero. On the relative dual its restriction satisfies the test
identity above with \(1_K\). Fubini's theorem turns the right side into
the pairing of \(u\) with \(x\mapsto\int_K e^{i\langle x,z\rangle}\,dz\).
Both functions paired with \(u\) are continuous, so agreement almost
everywhere gives equality everywhere (`value_zero`). At zero the integral
is exactly `volume.real K` in the whole relative space. Substitution of
\(Y=-H\) gives the sign in `heightFamily` and the projections in `projectedWeight`.
