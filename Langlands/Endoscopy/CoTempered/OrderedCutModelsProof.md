# Common orbital rows for the same ordered cuts

`orderedCutModels` proves [OrderedCutModelsStatement](OrderedCutModels.md).
Its first part gives a criterion for orbital coverage. Its second part
uses that criterion to obtain both comparisons in the `cuts` field of
[OrderedAnalysis.Data](OrderedAnalysis.md) at one representative, for the
same choice of cuts `Y`.

## Comparing the three rows

Suppose two rows have equal multisets of orbital terms. For each term
$a$, `Multiset.count_map` identifies its multiplicity with the cardinality
of the fiber of the enumeration over $a$. The two fibers therefore admit
a bijection. `Equiv.ofFiberEquiv` combines these bijections into a single
bijection of positions. This argument allows a term to occur repeatedly.

Matched positions carry identical terms, so their weights, representatives
and quotient measures agree. For [OrbitTransport](../Generic/PrincipalAdjoint.md)
take the identity automorphism and the unit conjugating element. The
stabilizer of a representative $x$ is closed as the equalizer of the
continuous maps $j \mapsto jxj^{-1}$ and $j \mapsto x$ on the identity
subgroup. Use the stabilizer Haar measure from the term's `compatible`
field on both sides. The identity maps preserve it and the ambient measure.
These choices give [CompareRows](../Classification/SwapOrdered.md).

Now let $\delta$ be a regular index of the second system. Its triple of
multisets belongs to the range of the first system by equality of `triples`.
Choose a preimage $\gamma$ there. Projecting this one equality gives the
source, positive and negative comparisons at the same $\gamma$, exactly
as required by `Covers`. The argument needs no bijection between the two
sets of regular indices.

## Descent and the original rows

The [product chart comparison](OrderedChart.md) takes the orbital and
matching hypotheses, the product chart, local solutions and grid span.
Its last conclusion gives `Y.TestGeometry` from the Levi charts, radical
condition, measured descent and lifts with orbital and compact averaging
formulas. For each of the ambient, positive and negative groups, `Standard`
supplies induction directly in the full even orthogonal case. In every
other case the second assertion of the [connected comparison](../Classification/OrderedConnected.md)
gives induction from the standard cuts. Apply [TestGeometry.inputs](../Classification/SwapDescent.md)
with these three comparisons, the ordered criteria, packet signs,
presentations, ordinary catalog when the extension is trivial, inner kinds
and row relabeling. This proves `Y.Inputs T.models`.

Fix an original representative with the stated determinant, ordered group
indices and twisting characters. `Common` supplies cuts `Z`, a group chart
and a heterogeneous equality of triples. The first assertion of the
[packet matching comparison](../Classification/OrderedMatching.md) gives
`Z.Realizes`. The original key has the ambient index by definition of
`Swap.original`. For each of the three index equalities, `PacketTable.group_eq`
and injectivity of the catalog index identify the corresponding local
groups. Substituting these equalities turns the equality of triples into
ordinary equality. The first part now gives `Y.groupOrbits.Covers Z.groupOrbits`,
completing [OriginalRows](../Classification/SwapEndoscopy.md). The geometric
data in `Geometry` and `Common` remain hypotheses.
