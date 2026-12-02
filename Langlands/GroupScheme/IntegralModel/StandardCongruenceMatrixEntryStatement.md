# Matrix entries of the standard general linear congruence groups

Renard, *Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, V.1, printed p. 104 (PDF p. 110), writes the identity-neighborhood
basis of the matrix group using matrices of the form
\(1+M_n(\mathfrak p_F^r)\), where \(\mathfrak p_F\) is the maximal ideal of the
valuation ring and \(r\) is positive. Here the matrix size \(n\) and depth \(r\)
are independent.

`Langlands.GroupScheme.GeneralLinear.StandardCongruenceMatrixEntryStatement`
compares this description with the positive levels of the standard integral
group scheme. For a commutative local domain \(R\) with fraction field \(K\), it
uses the original generic point map of `standardIntegralModel` and the
`rationalPointsEquiv` of its generic fibre. At level \(r\), membership in the
image of the kernel of reduction modulo \(\mathfrak m_R^r\) is equivalent to
each entry of the corresponding matrix minus the identity being the image of
an element of \(\mathfrak m_R^r\). The identity at each entry is over \(K\).
The statement applies to \(R=\mathcal O_F\) and \(K=F\) in either
characteristic. The topological assertion about the tower is given separately
by `Langlands.GroupScheme.LocalFieldIntegralModel.CongruenceNeighborhoodBasisStatement`.
