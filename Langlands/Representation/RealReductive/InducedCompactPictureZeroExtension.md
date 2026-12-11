# Extension by zero of the compact-picture kernel

For finite-dimensional unitary inducing coefficients, the compact-picture
kernel \(B_f\) acts on \(L^2(K,\delta.\mathrm{Space})\).
`ParabolicPair.inducedCompactPictureKernelAdjointRow` defines the continuous
function \(y\mapsto B_f(k,y)^*a\) for each \(k\in K\) and fibre vector \(a\).
Right covariance of \(B_f\) and unitarity of \(\delta\) give the inducing
covariance of this row, so its \(L^2\) class lies in the induced Hilbert
subspace \(S\).

Pairing the kernel action on \(v\in S^\perp\) against \(a\) gives the \(L^2\)
inner product of the adjoint row with \(v\). This product vanishes for every
row, so the kernel operator \(A_f\) annihilates \(S^\perp\).
The compact-picture intertwining formula with the Haar scalar \(c>0\) then
gives \(c A_f = J T_f Q\), where \(T_f\) is the integrated induced action,
\(J\colon S\hookrightarrow L^2(K,\delta.\mathrm{Space})\) is the inclusion,
and \(Q\colon L^2(K,\delta.\mathrm{Space})\to S\) is the orthogonal projection.

`exists_pos_map_and_comp_compactSupportInductionAction_orthogonalProjection`
gives the forward Haar pushforward with this value of \(c\).
