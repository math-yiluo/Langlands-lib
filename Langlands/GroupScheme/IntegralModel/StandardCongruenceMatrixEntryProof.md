# Positive congruence levels on generic matrices

`Langlands.GroupScheme.GeneralLinear.standardCongruenceMatrixEntry` proves
`StandardCongruenceMatrixEntryStatement` for a commutative local domain \(R\)
and its fraction field \(K\), with arbitrary matrix size and positive depth
\(r\). Its specialization to a local field gives the matrix description in
Renard, *Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, V.1, printed p. 104 (PDF p. 110).
[Statement](StandardCongruenceMatrixEntryStatement.md)

A point of the generic congruence subgroup is the image of an integral section
in the reduction kernel. `mem_standardIntegralModel_congruenceKernelAt_iff`
puts each entry of the integral matrix minus the identity in \(\mathfrak m_R^r\).
`standardIntegralModel_integralPointMap` sends the integral matrix to the generic
matrix by applying the coefficient map entrywise. That map carries the identity
entries over \(R\) to the corresponding entries over \(K\), so the integral
differences supply the required lifts.

Conversely, choose an integral lift in \(\mathfrak m_R^r\) for each entry of the
generic matrix minus the identity. Add the identity over \(R\) to the matrix
of lifts. Since \(r>0\), the lifts vanish modulo \(\mathfrak m_R\), so the
resulting matrix reduces to the identity. Its determinant has residue \(1\)
and is therefore a unit in the local ring. The matrix is thus invertible over
\(R\) and is congruent to the identity modulo \(\mathfrak m_R^r\) by
construction. `standardCongruencePoint` forms the associated point in the generic
congruence subgroup. By `standardCongruencePoint_matrix` and the chosen lift
equalities, its matrix over \(K\) equals the original matrix entry by entry.
Injectivity of `rationalPointsEquiv` then identifies the two generic points.
