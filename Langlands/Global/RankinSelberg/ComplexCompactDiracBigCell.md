# Diagonal contraction and phase cancellation on the complex big cell

Let \(Q(k)\) be the product of the norms of the trailing principal minors of
a unitary matrix \(k\). When \(Q(k)>0\), the upper–lower decomposition writes
\(k=bL\) with \(b\) upper triangular and \(L\) lower unipotent. Each trailing
minor is the product of the corresponding diagonal entries of \(b\).
Factoring that diagonal into phases and positive norms shows that the angular
polynomial is its own absolute value times the normalized inducing character
on the diagonal phases.

For \(t\geq 1\) set \(A=\operatorname{diag}(t^{n-1-i})_{0\leq i<n}\). The Lean
proof sets \(Y=ALA^{-1}\), which is lower unipotent. For \(j<i\), its entry
\(Y_{ij}\) is \(t^{j-i}L_{ij}\), and \(Q(k)|L_{ij}|\leq 1+n!2^n\).
The row-sum formula for the operator norm gives
\(\|Y-1\|\leq t^{-1}n(1+n!2^n)/Q(k)\).

Writing \(kA^{-1}=(bA^{-1})Y\), the proof splits \(bA^{-1}\) into its
diagonal units and an upper unipotent. Covariance of the dual extension gives
an inverse phase that cancels the phase in the seed. Each diagonal norm of
\(bA^{-1}\) is a successive corner ratio times the inverse diagonal entry of
\(A\). Splitting their complex powers leaves the product of the scale factor,
the compact weight, and the dual extension evaluated at \(Y\). The weight
and scale factor use twice the dual exponent because they use norms and the
dual extension uses squared norms.

Bernstein–Krötz construct the seed from a finite-dimensional spherical
matrix coefficient in *Smooth Fréchet globalizations of Harish-Chandra
modules*, §12.1.3 and Lemma 12.1 (PDF pp. 54–56). The opposite-unipotent
scaling follows §12.1.4. The trailing-minor ratios and angular phase
cancellation implement that scaling in the complex matrix model.
