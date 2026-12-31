# Polarized cones of a positive orthogonal set

`ChamberConesStatement` is a pointwise version of the signed cone formula
in J. Arthur, *A local trace formula* (1991), p. 22, (3.8) and the paragraph
following it. It uses the finite Euclidean root sets of `GMFamily`.

Let \(R\) be a root set in a finite-dimensional real inner product space
\(E\), let \(a\) be a Levi space, and let \(Y\) be a positive orthogonal
set for \(R,a\). For each parabolic \(P\) of Levi \(a\), write \(y_P\)
for the orthogonal projection of \(Y_P\) to `relativeSpace R a`.
For a point \(z\) of that space write \(x_{P,i}\) for the coordinates of
\(y_P-z\) in `chamberBasis`, indexed by the simple restricted roots of \(P\).
Choose \(h\in E\) regular for the restricted roots.
The statement asserts

\[
\mathbf 1_{\operatorname{conv}\{y_P\}}(z)
=\sum_P\prod_{i\in\Delta_P}
  \left(\mathbf 1_{x_{P,i}\ge 0}-
         \mathbf 1_{\langle i,h\rangle\le 0}\right).
\]

The direction \(h\) represents the real polarizing form by the inner
product. The displacement in Lean has the opposite sign from Arthur's
\(H-Y_P\). Thus a positively paired simple root requires \(x_{P,i}\ge0\)
and contributes \(+1\) there. A negatively paired root requires
\(x_{P,i}<0\) and contributes \(-1\) there. In each case the factor
vanishes elsewhere. Positive rescaling of a basis vector leaves these
tests unchanged. The weak and strict inequalities matter for lattice
counts. The equality includes points on the boundary, and the hull may
have dimension smaller than the relative space.
