# Isometric conjugacy of skew-adjoint matrices

`Langlands.Endoscopy.Tempered.BilinearConjugacyStatement` is an
auxiliary linear algebra result for identifying the regular fibers of
the classical slice invariants. These fibers occur in the approach by
orbital slices to the regular coefficient comparison in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3, Appendix
D.4, pp. 188–189. The statement uses the algebraic correction of a
conjugator by a square root of the operator comparing two forms.

Let $K$ be an algebraically closed field of characteristic zero and
$J$ an invertible matrix on a finite index set over $K$. Suppose
$J^t=J$ or $J^t=-J$. Let $A,B$ satisfy
$$
 A^tJ+JA=0,\qquad B^tJ+JB=0.
$$
If an invertible matrix $U$ satisfies $UA=BU$, then there is an
invertible $Q$ with
$$
 Q^tJQ=J,\qquad QA=BQ.
$$
The operators need not be semisimple. In the symmetric case this gives
conjugacy in the full orthogonal group. A determinant-one condition
requires a separate argument.
