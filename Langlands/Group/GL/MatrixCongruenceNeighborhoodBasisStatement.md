# The matrix congruence neighborhood basis

David Renard, *Représentations des groupes réductifs p-adiques*, French edition
of 9 July 2026, V.1, printed p. 104 (PDF p. 110), states that the compact open
subgroups \(K_r = \mathrm{Id}_n + \mathfrak p_F^r M_n(\mathcal O_F)\) form a
basis of neighborhoods of the identity in \(GL_n(F)\). The source uses the
letter \(n\) for both the matrix size and the depth; here the size \(n\) and
the positive depth \(r\) range independently.

`Langlands.GeneralLinear.MatrixCongruenceNeighborhoodBasisStatement`
quantifies over every nonarchimedean local field \(F\), in either
characteristic, and every size \(n\), including \(n = 0\). The group is
`Langlands.GeneralLinear n F`, the invertible \(n \times n\) matrices over
\(F\) with the topology of the units of the matrix ring. This is the
topology that `GeneralLinear.rationalPointsContinuousMulEquiv` compares with
the canonical topology on the rational points of the general linear group
scheme. \(\mathcal O_F\) is the valuation ring `𝒪[F]` and \(\mathfrak p_F\) is
its maximal ideal.

For a positive depth \(r\), the set \(K_r\) consists of the invertible
matrices \(A\) such that, for all indices \(i, j\), the entry
\(A_{ij} - \delta_{ij}\) is the image in \(F\) of an element of
\(\mathfrak p_F^r\). The statement asserts two things:

1. for every positive \(r\), the set \(K_r\) is the carrier of a subgroup of
   \(GL_n(F)\), and it is compact and open;
2. the family \((K_r)_{r > 0}\) is a basis of the neighborhood filter of the
   identity.

Only the entries of \(A\) are constrained, as in the source display. The
module `Langlands.Representation.Conductor.PrincipalCongruence` defines
`principalLevelOpenSubgroup` for sizes \(n + 1\) by entry conditions on both
the matrix and its inverse.
