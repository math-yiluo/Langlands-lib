# The split-rank bound for unitary groups

`unitarySplitRankOne` proves `UnitarySplitRankOneStatement` for the
unitary groups \(U(p,n-p)\) in Wallach, *Real Reductive Groups I*
(1988), Example 2.1.2(7), with the split rank defined by the Cartan
subalgebra in §2.3. The matrix calculation also covers the definite
realizations for \(n\le p\).

Differentiating
\(\exp(tX)\sigma(\exp(tX))=1\) at zero in the ambient real algebra
gives \(X+\sigma(X)=0\), where \(\sigma\) is the signature adjoint.
Evaluation at the sole matrix factor is an injective real linear map
on \(\mathfrak h\cap\mathfrak p\). Its image consists of Hermitian
matrices \(X\) with \(X+JXJ=0\). The Cartan and signature lemmas in
`SplitRankOneLinearAlgebra` give commutativity and bound the image
dimension by one. Subtracting the split center dimension preserves
that bound.
