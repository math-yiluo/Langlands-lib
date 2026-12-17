# Upper semicontinuity and decrease of the defect for a free deck action

`Langlands.Ngo.Hitchin.deltaAntitoneOnStrataFreeDeck` proves
`DeltaAntitoneOnStrataFreeDeckStatement`. This is the free deck action
form of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), 5.6.2 and 5.6.5, printed pp. 100–101
(`ngo-2010-fundamental-lemma-published`). The smooth commutative group
scheme on the pointed base and the identity relating its abelian rank to
the defect are hypotheses of this formulation.

Apply `deltaConstantOnStrataFreeDeck` with the given invertibility of
\(|W|\) and freeness of the deck action on geometric points. It gives
extension invariance and constancy on each normalization stratum. This is
where the two hypotheses on the groups enter. The rest of the proof uses
the general lemmas of `DeltaSemicontinuityReductionProof`.

For a geometric point \(s\) of the pointed base with image \(y\), apply
`deltaAtPoint_closedPoint` to the composite with `forgetToRegular`.
Extension invariance identifies its geometric defect with \(\delta(y)\).
The assumed rank identity now reads \(r+\delta(y)=n\).
By `isClosed_le_of_rank_add` and `chevalleyRankSemicontinuity`, the locus
\(\{\delta\ge m\}\) is closed. Indeed, its complement is the open locus
where the abelian rank is at least \(n+1-m\), with subtraction truncated
at zero. `isLocallyClosed_eq_of_isClosed_le` removes the closed locus
\(\{\delta\ge m+1\}\) from \(\{\delta\ge m\}\) to obtain the level set.

For each radicial stratification in the statement, choose the constant
value \(d(i)\) on each stratum \(i\). Thus \(\delta(y)=d(\mathrm{label}(y))\).
If \(i\le j\), the closure of stratum \(j\) contains stratum \(i\) and lies
in the closed locus \(\{\delta\ge d(j)\}\). Since stratum \(i\) is nonempty,
\(d(j)\le d(i)\). This is `antitone_of_isClosed_le`.
