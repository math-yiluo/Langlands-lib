# The real Iwasawa subgroup and its compact complement

`IwasawaCoordinates.iwasawaANSubgroup` pulls the Iwasawa subgroup \(AN\)
back from the group of units of the ambient real algebra to \(G\).
Its elements are the products \(\exp X\exp Y\) with \(X\) in the split
subspace and \(Y\) in the positive restricted eigenspace sum. The
continuous multiplicative equivalence `iwasawaANSubgroupToUnits`
identifies this subgroup with its unit-group realization.

Multiplication of the closed subgroup \(AN\) and the compact subgroup
\(K\) is proper. The two subgroups have trivial intersection, and the
Iwasawa decomposition supplies surjectivity. This gives
`iwasawaANCompactHomeomorph`. The exponential covariance and
normalization of the Iwasawa weight imply
`iwasawaWeight_iwasawaANSubgroup_mul`.

The factorizations use the Iwasawa subgroups in Wallach, *Real Reductive
Groups I* (1988), §§2.1.6–2.1.7 and Theorem 2.1.8(2), with \(AN\) before
\(K\). The weight is obtained from the logarithm of the \(A\)-factor, as in
§3.6.1(3).
