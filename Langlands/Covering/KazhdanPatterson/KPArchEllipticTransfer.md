# Real elliptic transfer in a skew coordinate

`OnEllipse s c x` specifies a matrix family on $w>\sqrt{4-s^2}$. Its logarithmic central scale is $c$, its projection has determinant one and real trace $s$, and the real skew entry of this projection has square $w^2$. For a real field this admits both signs of the skew entry. `ellipse` gives a concrete family by multiplying
$$
 \frac12\begin{pmatrix}s & D+w\\ D-w & s\end{pmatrix},\qquad D=\sqrt{w^2+s^2-4},
$$
by $e^c$. This formula comes from solving the trace, skew and determinant equations with equal diagonal entries. The definition returns the identity off the domain $w^2+s^2\ge4$.

For $s^2\le4$, `integral_elliptic_halfTransfer` equates the integral of a bi-unitary invariant test along any such family with the integral of `halfTransfer` along a family with parameters $s^2-2,2c$. The parameters come from squaring a matrix of normalized determinant one and doubling the logarithmic scale. Both integrals use Lebesgue measure on the respective open rays. The equality includes degenerate traces. It describes the scalar calculation in this coordinate and does not identify a quotient Haar measure.

Indeed, `lengthParam_polar` and `lengthParam_sq` give excess $w^2+s^2-4$. The source reduces by `eq_profile` to the radial profile at that excess. `halfTransfer_polar` identifies the target with its half-angle profile since the skew entry enters only through its square. The equality follows from `halfProfile_elliptic`.

For the explicit family, `continuousOn_ellipse` checks continuity on the closed ray via matrix entries. `integrableOn_ellipse` proves integrability for continuous compactly supported tests, since the absolute normalized skew entry maps the compact support to a compact set containing all ray parameters where the test is nonzero. This applies on the target as well by the continuity and compact support results for `halfTransfer`.
