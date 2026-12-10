# Compact transport of Langlands data

`compactConjugateLanglandsData` proves `CompactConjugateLanglandsDataStatement`.
For every parabolic pair \(P\), every element \(k\) of the maximal compact
subgroup, and every Langlands datum \((P,\sigma,\nu)\), the theorem gives a
Langlands datum on the pair \(kPk^{-1}\) and a compact conjugacy from the
original datum to the transported one.

Conjugation identifies the Levi centralizers and carries their continuous real
characters by composition with the inverse. The square-character description
therefore identifies the zero Levi subgroups. The transported representation
acts on the same Hilbert space, and the conjugation isomorphism identifies
invariant subspaces and compact orbits. Under the pushforward of Haar measure
on the squared-character kernel of the zero Levi, a transported matrix
coefficient pulls back to the original coefficient. Its tempered
\(L^{2+\varepsilon}\) bounds follow for every \(\varepsilon>0\).

The parameter on the conjugate split subspace is
\(\nu\circ\operatorname{Ad}(k)^{-1}\). The root correspondence and
adjoint-invariance of the trace form identify the trace-dual vectors for the
two sets of positive roots and give the required strict inequalities. This
transport implements the compact-conjugacy relation on Langlands data using
`ParabolicClosedChamberConjugation` and `ParabolicConjugation`.
