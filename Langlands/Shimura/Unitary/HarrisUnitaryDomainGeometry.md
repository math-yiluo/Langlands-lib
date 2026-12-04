# The real geometry of the Harris norm-one domain

The module concerns the real Harris norm-one group `HarrisUnitaryGroup`,
its compact subgroup `harrisUnitaryCompact` and the homogeneous space
`HarrisUnitaryDomain`, all built from families of complex \(n\times n\)
matrices indexed by a type \(I\) with a distinguished index \(d\). In
applications \(I\) is the set of real embeddings of the totally real
field.

`mem_harrisUnitaryCompact_iff`: an element of the norm-one group lies in
the compact subgroup exactly when each of its matrix factors \(g_i\)
satisfies \(g_ig_i^*=1\). At \(d\) the signature matrix is an ordinary
unitary involution. For an element that already preserves the Hermitian
form, commuting with it is equivalent to ordinary unitarity. At the other
embeddings the signature matrix is the identity.

`isCompact_harrisUnitaryCompact`: the compact subgroup is the continuous
image of a closed subset of a product of ordinary unitary groups, namely
the tuples whose factor at \(d\) commutes with the signature matrix.

`locallyCompactSpace_harrisUnitaryGroup`: for finitely many embeddings,
the norm-one group is closed in the unit group of the matrix product, so
it is locally compact.

`contractibleSpace_harrisUnitaryDomain`: the homogeneous space is
contractible. For a group element \(g\) take \(Q=gg^*\) in each matrix
factor. It is positive definite, and conjugation by the signature matrix
sends it to its inverse. The continuous functional calculus gives a
self-adjoint logarithm \(\log Q\), and this conjugation reverses its sign.
Thus \(\exp(t\log(Q)/2)\) belongs to the norm-one group for
\(0\le t\le1\) and depends continuously on \((t,g)\). Right
multiplication of \(g\) by an element of the compact subgroup leaves
\(Q\) fixed, so the path descends to the homogeneous space. At \(t=0\) it
is the identity coset. At \(t=1\) its representative \(p\) satisfies
\(p^2=Q\) and \(p^*=p\), so \(p^{-1}g\) lies in the compact subgroup and
\(p\) represents the coset of \(g\). These endpoints give a homotopy from
a constant map to the identity.

This realizes the contractibility of the homogeneous space recalled in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., Chapter VII, §2, printed
pp. 139–140 (`borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`),
by an explicit construction in the matrix model. The same compact
subgroup is used in their proper-action argument in §2.1.

Compactness of the unitary stabilizer as a subspace is `compactSpace_harrisUnitaryCompact`. [The Harris arithmetic quotient](HarrisArithmeticQuotient.md)
