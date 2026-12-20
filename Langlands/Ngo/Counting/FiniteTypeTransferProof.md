# Inverse pullback along a refinement of orbit quotients

The theorem `Langlands.Ngo.Counting.finiteTypeTransfer` proves the comparison in
[FiniteTypeTransfer](FiniteTypeTransfer.md) by applying
[cover descent](CoverDescentProof.md) to the geometric kernel of the
transition between quotient groups. The compact support groups and their
pullbacks are supplied, with separated comparison and localization as in
`FiniteTypeTransferStatement`. The two orbit quotients may be nonseparated.

## The cover and its translations

For the refinement \(L'\subseteq L\), `latticeRefinement` gives the unique
map \(r:Y'\to Y\) satisfying \(r\circ\pi'=\pi\) and proves that it is
finite étale and surjective. By `latticeTransition`, the map of group
quotients \(f:Q'\to Q\) satisfying \(f\circ q'=q\) is also finite étale
and surjective. The same theorem gives equivariance of \(r\) and the torsor
property for the kernel of \(f\).

Write \(h= f(\bar k)\). The lemmas in
[EtaleTransferGeometry](EtaleTransferGeometry.md) show that \(h\) is
surjective and \(\Gamma=\ker h\) is finite. By `translationComm` and
`translationOne`, translations by \(\Gamma\) act over \(Y_{\bar k}\).
`translationMul` gives the composition law, and `EtaleTransfer.galois`
turns the torsor property into the local covering condition on test schemes.
Cover descent now gives, in each degree \(i\), an injective pullback
\(t=r^*\) with image \(D.H(Y',i)^\Gamma\).

## Restricting pullback

Since \(q'\) is surjective on geometric points by `latticeGroup`, the
character equality on \(G(\bar k)\) implies \(\chi'=\chi\circ h\).
Let \(U\) be the \(\chi'\)-space upstairs and \(S\) the \(\chi\)-space
downstairs. The lemma `inverseOnInflatedSpace` proves two submodule facts.

* \(U\subseteq\operatorname{im}t\). Each kernel element acts on \(U\) by
  the scalar \(\chi(1)=1\), so this follows from the image calculation.
* \(S=t^{-1}(U)\). Write \(A_p\) and \(B_q\) for translation pullbacks
  upstairs and downstairs. Equivariance gives \(A_p t=t B_{h(p)}\), so
  \(v\in S\) implies \(tv\in U\). Conversely, if \(tv\in U\), lift
  \(q\in Q(\bar k)\) to \(p\) under \(h\). Then
  \(t B_q v=A_p tv=\chi'(p)tv=t(\chi(q)v)\). Injectivity gives the
  eigenvector equation for \(q\).

`Submodule.comap_equiv_self_of_inj_of_le` therefore identifies \(S\) with
\(U\) by restriction of \(t\). Its inverse \(e_i\) satisfies
\(t e_i(w)=w\), which determines the family uniquely by injectivity.
For any two restrictions of geometric Frobenius, the two vectors
\(e_i(F'_i w)\) and \(F_i(e_i w)\) pull back to the same vector by
`T.frobenius`. Injectivity again gives their equality.
