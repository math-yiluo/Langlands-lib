# Commutation of normalized matrix radial trace operators

Let \(a_i\) be pairwise distinct elements of a field \(K\), and let \(D_i\) be derivations over a commutative base ring \(k\) with \(D_i a_j=\mathbf{1}_{i=j}a_j\). The \(k\)-linear maps \(P_i\) commute and satisfy \(P_i(bf)=(D_i b)f+bP_i f\). The ordered root matrix \(B\), symmetric coupling matrix \(C\), and correction \(H=\operatorname{diag}(\sum_j C_{ij})-C\) are the matrices of `MatrixRadialLaxCoefficients`. Set
\[
L=\operatorname{diag}(P_i)-B,\qquad
Q=\sum_i(P_i^2-(n-1)P_i).
\]

`MatrixRadialLaxCommutationStatement` gives \( (Q-2H)L=L(Q-2H)\), with \(Q\) acting entrywise on vectors. The product rule for \(Q\) and the root derivative formulas give the \(i\)-th entry of \(QLF-LQF\) as
\[
2\sum_j \bigl((D_i C_{ij})F_j+C_{ij}(P_i-P_j)F_j\bigr).
\]
Expanding \(HLF-LHF\) gives the same sum without the factor of two. In this calculation `matrixRadialLaxCoefficient` identifies \(BH-HB\) with the diagonal matrix of \(D_i(\sum_j C_{ij})\), which cancels the derivative of the diagonal part of \(H\).

`matrixRadialLaxPowerSum_commute` gives \(Q S_r f=S_r Q f\) for \(S_r f=\sum_i (L^r(f\mathbf{1}))_i\). The correction \(H\) annihilates constant vectors because its row sums vanish. Its column sums vanish by symmetry, so it also disappears after summing the entries of the output vector.
