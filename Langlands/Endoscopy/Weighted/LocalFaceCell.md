# Rational points of a face Levi

The ordinary splitting in Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, arXiv:2611.26750v1, Lemma 16.14, (16.2.2), uses
local parabolic descent. This module supplies its point and weight inputs
for `RationalLie.ToralCell.integral` from the pinned local data of §16.1.

Let $M$ be the fixed Levi in $G$. Let $\nu$ be a rational cocharacter of
the common torus whose zero roots contain the roots of $M$. Under
`LocalLevi.Integral`, its lift to the integral model defines a cell Levi
$L$ with inclusion $i_L$. The image of $M$ centralizes $\nu$, so
`LocalLevi.faceMap` factors the inclusion of $M$ through $L$.
`LocalLieFamily.facePoint` sends the rational endpoint of each original
class to the Lie algebra of $L$ by this map. Functoriality of the
differential proves that its image by $di_L$ is the original ambient point.

`toral_point` uses `OrdinaryChart.ambient_conjugate` to conjugate each
ambient point over a separable closure to the prescribed toral tangent.
The parameter is regular, and the ambient Weyl group order is a unit in
the field. Thus `full_of_pinning` identifies the full geometric
centralizer with the pinned torus. `toralConjugation` descends the torus
centralizer. This gives `facePoint_cell` using the reductive fibres of
the model.

`LocalLevi.radical_le` proves reverse inclusion of the radicals of two
nested parabolics. It uses root signs on the common split torus over
the separable closure, then faithfully flat descent of the inclusion.
For $l\in L(F)$, $u\in U_\nu(F)$, $k\in G(\mathcal O_F)$,
`faceWeight_factor` discards $k$ by right invariance and moves $u$ past
$i_L(l)$ by conjugation. The resulting radical element lies in the
radical of every refining chart. Left multiplication by that element
fixes each chart height. The projected weight therefore equals the
weight at $i_L(l)$.
