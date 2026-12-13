# Rank-two multiplicity one from discrete trace comparison

`Langlands.KazhdanPatterson.kpRankTwoMultiplicityFromTraces` proves
`KPRankTwoMultiplicityFromTracesStatement`. This is a conditional
reduction of `KPRankTwoStrongMultiplicityOneStatement`. It uses
`KPRankTwoCentralCharacterAgreementStatement` and
`KPRankTwoDiscreteTraceComparisonStatement` as hypotheses. It treats
all genuine discrete subspaces in the given quotient, with no supplied
linear lift.

## Counting the summands

`HasSimpleProductTrace.subsingleton` applies to an indexed family of
products of irreducible admissible characters. If the convergent sum is
one irreducible product character, `Langlands.Character.productTraceMultiplicityOne`
gives a unique index. If the sum is identically zero and an index $i$
exists, adjoin one more copy of the term at $i$, indexed by the right
summand of $\iota\sqcup\{*\}$. By `HasSum.sum` the new sum equals the
single product at $i$. The same theorem would identify the two distinct
indices $i$ and $*$, a contradiction. Thus in either case there is at most
one index.

## From the count to equality

Take $V,V'$ with common local components almost everywhere. Central
character agreement gives one continuous central character $\chi$ acting
on both. Let $T$ be the finite set where the common component hypothesis
fails. The comparison gives an enlargement $S$ of $T$. Consider all
genuine discrete subspaces with central character $\chi$ sharing a local
component with $V$ at every finite place outside $S$. This set contains
$V$ and $V'$.

Membership is preserved by an ambient bounded intertwiner mapping a
member isometrically onto another irreducible subspace. Indeed, the
kernel and central scalar equations pass to the image by linearity and
equivariance. The local conditions pass by
`IsKPL2RightTranslationIsotypic.map_isometry`. Thus
`exists_orthogonal_packet` supplies a pairwise orthogonal family $A$
containing $V$ whose closed sum contains every member, in particular $V'$.
Both lemmas are in `KPDiscretePacketDecomposition`.

Apply the comparison to $A$ and count its summands using the local tests
at $S$. Since $V\in A$, every summand equals $V$. Its closedness gives
$V'\le V$, and irreducibility of $V$ and nonvanishing of $V'$ give
$V'=V$ as submodules. This implements the separation step of the
argument described in `KPRankTwoDiscreteTraceComparisonStatement`.
