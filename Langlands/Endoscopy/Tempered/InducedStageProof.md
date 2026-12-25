# Passing from a proper induction to the local system

The theorem `inducedStage` proves `InducedStageStatement`. It combines `singlePair` (the proof of `SinglePairStatement` in `Langlands.Endoscopy.Tempered.SinglePairProof`) and `centralExchange` (the proof of `CentralExchangeStatement` in `Langlands.Endoscopy.Tempered.CentralExchangeProof`) with strict descent to the residual key and three lemmas on the fields of `InductionInput`.

## Descent to the residual key

Since the local system presents every key, `Presents` makes temperedness of a key equivalent to Arthur length one for each of its blocks. `inducedStage` uses the block equality `q.blocks` of the presentation twice. Each block of the residual parameter is a block of the given one, so the residual parameter is tempered. Each inserted block is also a block of the given one and so has Arthur length one. Properness gives strict descent by `ProperInduction.smaller` for `q.proper`. The private lemma `smaller_packet` applies the tempered stage of the induction hypothesis `(L.claims C).Below G` at the smaller index. It gives multiplicity freeness and temperedness of the members at the residual key. Destructing the key identifies its extension field with the one used in the table.

## The central comparisons

`InductionInput.central` treats the two alternatives of the field `shift`.

* When every inserted block has other type, `ZeroOnSecond` holds for every representative: it quantifies over the empty type of inserted good pairs. So `CentralMatches` holds vacuously. The private lemma `det_of_dual_dim` shows that the determinant of the all-ones vector `z` vanishes in the even orthogonal case. The determinant is the sum modulo two of the dimensions of the good blocks. The total degree is the sum of the dimensions of the bad multiset, of the good blocks and of the conjugate dual of the bad multiset. The two bad multisets have equal dimension since conjugate duality preserves dimension, and the degree of an even orthogonal index is even.
* For the second alternative `centralExchange` supplies both comparisons from the empty bad multiset, semisimple parameters and `ExchangeRows`.

Now `singlePair` applies to the given supported tests. Its other hypotheses are the fields `proper`, `single`, `disjoint` and `assigned` of `InductionInput` and the multiplicity freeness at the residual key. It gives the pairing, multiplicity freeness, the specified realization, the second endoscopic identity and the full local intertwining relation.

## The principal identity

`PrincipalInduction.ecr1` proves `D.ECR1 x`. Temperedness makes the Arthur element zero by `PacketTable.sArthur_eq_zero`. Reindex the target sum by the occurrence equivalence `N.matchOcc` and split it as a sum over residual occurrences. On each induction use `Summands.trace_scalar` with the identity operator and scalar one on each summand. This identifies the ordinary induced trace sum in `PrincipalInduction` with the connected packet value, with the same index factor.

## Temperedness of the members

`tempered_retract` shows that a retract of a representation tempered modulo the center is tempered modulo the center, when it is admissible. It restricts the unitary central character along the inclusion of a summand. Pulling a smooth functional back by the projection and applying it to the included vector gives the same coefficient norm on the quotient by the center. So the \(L^{2+\varepsilon}\) estimates follow from those on the full induction. `PreservesTempered.members` applies it to each summand of the splitting at a residual class. The induction is tempered by `PreservesTempered`, the inserted blocks having Arthur length one, and the packet labels are admissible by construction. Reindexing by the same occurrence equivalence gives temperedness for every target member.
