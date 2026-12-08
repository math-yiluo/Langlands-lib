# The contracting subgroup for Iwasawa decomposition

Wallach, *Real Reductive Groups I* (1988), §§2.1.6–2.1.7, associates the
positive restricted root spaces to the \(N\) factor. The Lean proof realizes
this factor using limits of conjugations in the finite-dimensional real
ambient algebra.

For a unit \(q\), write \(C_m(x)=q^{-m}xq^m\) for \(m\in\mathbb N\).
`contractionSpace` is the subspace of \(x\) with \(C_m(x)\to 0\).
`contractionSubgroup L q` consists of the \(u\in L\) with \(C_m(u)\to 1\).
The topology of the units identifies the latter condition with membership
of \(u-1\) in `contractionSpace q`. Finite-dimensional subspaces are closed,
so the contracting subgroup is closed when \(L\) is closed. Elements of
\(L\) commuting with \(q\) normalize the contracting subgroup.

If \(q^\dagger=q\), the adjoint identities for multiplication give
\(B(C_m x,z)=B(x,C_m z)\) for the involution trace form \(B\). For \(x\)
contracting and \(z\) commuting with \(q\), passage to the limit gives
\(B(x,z)=0\). The involution exchanges \(C_m\) with its inverse, so
\(B(C_m x,(C_m y)^\dagger)=B(x,y^\dagger)\). This gives \(B(x,y^\dagger)=0\)
when \(x\) and \(y\) both contract.

For \(q=\exp H\), a \(\mu\)-eigenvector of \(\operatorname{ad}H\) is scaled by
\(e^{-m\mu}\) under \(C_m\). The positive eigenspaces therefore contract.
To prove the converse in the realized Lie algebra, split a contracting
vector into a positive component and a sum of zero and negative components.
The remainder after subtracting the positive component still contracts.
It is orthogonal to the zero and negative components by the two trace
identities, hence vanishes by positivity. Differentiating
\(\exp(tX)-1\) at zero in the closed contraction space, and using
conjugation equivariance of the exponential for the reverse inclusion,
identifies the Lie algebra of the contracting subgroup with this positive
sum.

`bijOn_expUnit_contractionSubgroup` uses a sufficiently large inverse power
of conjugation to move elements or Lie algebra vectors into the local
exponential chart of the closed subgroup. The chart and equivariance give
surjectivity and injectivity. At any element of the subgroup,
`exists_contractionLog_extension` fixes one such power and composes
conjugation, the ambient chart logarithm and inverse conjugation. This gives
a smooth ambient extension of the inverse on a neighborhood.
