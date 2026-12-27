# A common cell from a refined standard face

`ComponentEuler.FixedWeyl.RefinedFace` gives subgroup tests for a pair
of removed-root faces \(s,t\) and a representative \(x\). Write \(Q\)
for the inducing subgroup and \(N\) for the kernel of its projection
viewed in the ambient group. The tests are

* \(s\subseteq t\) and \(M_t\le M_s\),
* \(M_s\cap P_t=M_s\cap xQx^{-1}\),
* \(M_s\cap U_t\le xNx^{-1}\),
* \(P_s\cap xQx^{-1}\le P_t\).

They imply the refinement conditions of `CellData.Refines` and put
\(M_t\) inside \(xQx^{-1}\). For \(z\in U_t\), write \(z=mu\) by
projection in \(P_s\). Since \(u\in U_s\le U_t\), the factor \(m\)
belongs to \(M_s\cap U_t\). This proves the radical product inclusion
used by `canonicalCell_atFace`.

`exists_common_cell` chooses the cell of the refined semidirect
decomposition using only \(x,t\), assuming the indicated topology of
the terminal family and a positive smooth normalizing character. Every
stable face satisfying the tests and the inverse-coset condition realizes
this same cell. Where the refined Levi fails the source inclusion, the
tests are impossible and the choice of data is immaterial.

`Bruhat.exists_cover` applies this simultaneously with \(t\) a function
of the Weyl element and the source intersection index. The Bruhat
compatibility supplies the inverse-coset condition for fixed indices.
This is the common-cell step in the internal cancellation argument for
the comparison of AGIKMS Theorem B.2.3(5) and §§B.4–B.5 in the setting
of Proposition B.3.2(2a).
