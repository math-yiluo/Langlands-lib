# Completed root quotients with selected places

In the Euler factorization of Kazhdan and Patterson, *Metaplectic forms*,
§II.1, pp. 109–110, the unramified tail is a product of partial spherical
quotients. `KPCompletedRootQuotientStatement` expresses a single such quotient
as \(D_S(s) Q_S(s)\) in a right half-plane uniform in \(S\). Here \(D_S\)
is the product of reciprocal local factors at the selected finite places and
the infinite places. In each root variable, \(Q_S\) has a common holomorphy
domain as \(S\) varies.

The proof uses the Euler product comparison
`exists_kpPartialSphericalFactor_completion`. It defines \(Q_S\) by
dividing the quotient with no selected finite places,
\(\Lambda(s)/(\Lambda(s+1)D_\varnothing(s+1))\), by the product of the
selected finite reciprocal factors at \(s+1\). The first quotient is
meromorphic in one variable. Its nonanalytic locus is closed and nowhere
dense. For a character with absolute value \(\|\cdot\|^\beta\), the additional
denominator zeros all lie on \(\operatorname{Re}s=-\beta-1\), by
`re_eq_neg_of_finiteHeckeDenominator_eq_zero`. The union of that line with
the nonanalytic locus is closed and nowhere dense. This covers the zeros
at all finite places without a discreteness assumption on their union.

When a selected-place integral is regularized by \(D_S(s)\), the comparison
absorbs that factor into its holomorphic numerator. Only the common
exceptional set for \(Q_S\) then enters from this root.
