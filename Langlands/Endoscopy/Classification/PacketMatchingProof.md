# From the two table relations to orbital tests

`Langlands.Endoscopy.Classification.PacketTable.Orbital.packetMatching` proves [PacketMatchingStatement](PacketMatching.md), the comparison for [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.6, (ECR1), (ECR2) and Remark 1.6.1. The proof uses the row and point normalizations described in [LocalIndexStatement](LocalIndexStatement.md).

## Comparing one equation

`Datum.coefficient_eq` compares the raw coefficient functions pointwise. For a point in the matching locus the equality follows by multiplying `normalized` by the common discriminant quotient. Off that locus both extensions vanish. Substitution gives `raw_iff`. The equivalence in [Transfer.MatchingProof](../Transfer/MatchingProof.md) for the given compatible measures, convergence proofs and transversals then gives `equations_iff`. In particular the supplied representatives can be used even though the raw equations quantify over all choices.

For the principal relation `Rational.matches_rows` gives the normalized equations. The two `OrbitChart` maps use the measure and twist fields of the principal chart. Their pullbacks are precisely the maps in `UsesMatchingData`. For the ordered relation, `source_apply` evaluates the right translate and `target_apply` evaluates the tensor of the two restrictions. Any target witnessing `Ordered.Matches` on a tensor equals this target by function extensionality. Conversely the target itself witnesses the existential quantifier. The equivalence of raw and normalized equations thus applies in both directions on the actual tensor.

## Which tests occur

Restriction of a connected test is injective by the zero condition outside the subgroup. Extension by zero from the open subgroup is a right inverse. For the ambient test the support condition becomes

$$z r^{-1}\notin G^\circ\ \Longrightarrow\ f(z)=0.$$

For a connected group this is automatic. For even orthogonal groups and a positive representative, right multiplication by $r^{-1}$ preserves membership in the identity subgroup. For a negative representative $r$ is outside that subgroup. This excludes the split zero-dimensional case because `ZeroAction.endpoint` identifies all its points by extensionality of linear maps on the zero space. Away from this endpoint the index comparison in `localIndex` gives index two. `Subgroup.mul_mem_iff_of_index_two` then interchanges membership and nonmembership under multiplication by $r^{-1}$.

To prove injectivity of the source map, write each $z$ on the allowed coset as $p(y)r$ using surjectivity of $p$. Off it both tests vanish. Given a rational test, pull it back by $p^{-1}$ to the subgroup, extend by zero, and right translate by $r^{-1}$. The displayed support condition holds and right translation by $r$ recovers the original values.

## Reading the installed predicates

The lift after lowering a choice is the same record. Two evaluations of `Function.update` give `datum_eq`. At the two indicated embeddings, the atlas lookup equalities reduce the installed predicates to the chart equations. `Charts.gl_iff` and `Charts.ord_iff` now follow from the preceding comparisons. `Charts.embeddingAt` transports the test pair across `datum_eq` and supplies the orbital comparison in [OrderedMatching](OrderedMatching.md). `Charts.groupChart` uses central and torus measure compatibility on the stable space. It packages the comparison with supplied identifications of the class lists and the two quotient integrands, including their measure comparisons. Its inputs use the same maps on tests as the orbital comparison.

Finally `localIndex` converts ECR1 and ECR2 to identities with the actual subgroup indices. This uses its scaling of connected tests and of tensors and leaves the full source test unchanged. Replacing the principal predicate by its equivalent raw equation gives `principal_iff`. For ECR2 specialize at $s$ and use either the equality of the initial choice with the prescribed one or `datum_eq` for the selected table. Each matching pair gives the very same ambient packet value, so transitivity gives independence of the two target products at this fixed embedding.

`Atlas.atChoice` applies the comparisons directly to an arbitrary choice on the installed table by lowering that choice. `Atlas.allChoices` first substitutes an equality identifying a given table with the installed one. For any conclusion depending on both transfer data and choice, it then suffices to establish the conclusion on lifts, since lifting the lowered choice returns the original record.

## A nonzero match on the prescribed row

`Charts.torus_unit` takes the nonzero source test, a nonzero orbital difference and compatible measures from [OrderedUnitMatchProof](OrderedUnitMatchProof.md) before quantifying over charts. The symplectic source is identified with $\mathrm{SL}_2$. The positive group is a point and the negative identity subgroup is identified with the elliptic torus. The unit target evaluates to one on this connected product. The source and target tests come from the specialization of `orderedUnitMatch` to `C.table`, followed by `C.datum_eq`.

For these same tests, [Ordered.equations_of_torus](OrderedTorusRows.md) uses regular torus coordinates on the chart rows, stable point evaluations, two rational representatives per row, individual coefficient comparisons and identifications of the two full orbital integrals. The coefficient comparison uses the residue-normalized absolute value, the scalar `padicLambda d ψ` and the factor `normWeight d t` for the prescribed $t$. The geometric identifications for this embedding and these Haar measures are hypotheses. `Datum.equations_iff` gives the raw Whittaker equation `C.ordMatch f h`, and `Charts.ord_iff` gives `C.datum.Matches f h`. Thus an empty predicate fails on a supported pair at the installed embedding.

Finally, given `ZeroAction` and **ECR2 on `C.table.row` at `x`**, `Charts.ordered_of_row` gives the equality of `B.pointProduct C.datum h` with the ambient `B.pointDistribution` at $s$ evaluated on this very $f$. Existence of the match uses neither character relation. The pointwise comparison does not establish existence of a chart with the stated geometric identifications.
