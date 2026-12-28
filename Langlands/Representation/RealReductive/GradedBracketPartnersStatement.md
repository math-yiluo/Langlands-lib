# Ordered homogeneous vectors and their partners

Let \(L\) be a finite-dimensional real Lie algebra, \(D\in L\),
\(E_k=\ker(\operatorname{ad}D-k)\) and \(f:L\to\mathbb R\) linear.
Suppose for each positive integer \(k\) that the pairing
\[
 E_k\times E_{1-k}\longrightarrow\mathbb R,\qquad (X,Y)\longmapsto f([X,Y])
\]
has zero left kernel. `GradedBracketPartners` gives a finite list of
positive nondecreasing integral weights \(w_i\), vectors \(X_i\) of
those weights and vectors \(Y_i\) of weights \(1-w_i\). For each
positive integer \(k\) the \(X_i\) of weight \(k\) span \(E_k\).
For \(w_i=w_j\) one has \(f([X_i,Y_j])=\delta_{ij}\).

This internal linear algebra lemma gives the equal-weight part of the
triangular pairing used in `GradedWhittakerGeneration`. It follows by
dualizing the injection \(E_k\to E_{1-k}^*\), lifting the coordinates
of a basis, then sorting the combined lists. There are only finitely
many relevant weights by `Module.End.finite_hasEigenvalue`. For a form
vanishing above weight one, the remaining triangular zeros follow
from addition of weights under the bracket.
