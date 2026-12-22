# Ambient terminal degree from the assigned Levi constituent

This is a consequence of `RationalInductionRank` and `RationalAssignedOpposite`
for the cases of exchanged supports in AGIKMS, Appendix B.3. It uses the
connected opposite-induction comparison of Theorem B.2.3(5) as a hypothesis,
along with the identification of the family of parabolics in the terminal
complex with the rational chart.

For a connected Levi in arbitrary coordinates, `rankOfIrreducible` pulls the
coefficient back twice, first to the concrete Levi and then to the standard
Levi of the chart. Both pullbacks preserve irreducibility. The result
`standardInductionSupport` supplies a support $I$ whose cardinality is common
to the cuspidal ranks of all the irreducible subquotients of standard induction.
The unit isomorphism on the Levi, the inverse of `inductionChartIso` and the
counit on the ambient group identify the chart pullback of concrete induction
with this standard induction. Transporting subquotients through that isomorphism
gives the required rank $t=|I|$ in the original coordinates.

The relation `IsAubertDual` includes membership of the source in a cuspidal
series. This implies irreducibility by pullback along the chart equivalence.
Thus `insideComparison` for a Levi contained in the identity component and
`pairComparison` for two exchanged Levi supports can both choose the rank from
the given connected dual pair. In `restrictionComparison` a nonzero proper
subrepresentation of each restricted irreducible coefficient gives the first
support of such a pair via `restrictionPair`. The given duality relates those
two first supports.

Each construction returns the rank together with a `FullComparison` for the
full induced objects. Its terminal degree is the number of ambient simple
roots minus that rank. The case where restriction of a disconnected Levi
coefficient remains irreducible requires a separate comparison.
