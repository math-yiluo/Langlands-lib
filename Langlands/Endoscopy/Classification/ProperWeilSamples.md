# Proper packets from Weil weights and finite tests on labels

This is an internal criterion for the non-tempered proper case of the local comparisons of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.6 and 1.10. It combines the [finite tests on inducing labels](ProperHeadTests.md), the [orbital identities with Weil weights](ProperWeilPairs.md), and the [matrix version of proper descent](ProperPairCoordinates.md).

Fix a tensor catalogue, reciprocity data and a map $\nu:W_E\to U$ admitting [compatible inducing coordinates](ProperCoordinateCriterion.md). `Along.weights` assigns $\eta\circ\nu$ to each catalogue character $\eta$. The assignment uses existence of the coordinates only to prove continuity.

`Along.comparison_iff` fixes matrix identifications for the given groups. For any family of head tests, passing those tests on the given representations and satisfying `WeilPairs` is equivalent to the existence of inducing coordinates realizing $\nu$ for which the rows are coherent and `MatrixPairs` holds. In each direction `HeadTests.coherent_iff` gives the comparison on representations and `WeilPairs.iff_matrix` gives the comparison on tests, with the same identifications.

`LocalSystem.proper_weil_samples` takes the head tests fixed by the reference heads, before comparing the assigned labels. Assume the determinant and twist compatibilities of the supercuspidal map, the tests and orbital condition above, the mixed Levi and reflection results, the pure and lower-rank hypotheses, reflection data and proper charts, principal reduction, simple-side overlap geometry and both induction trace formulas. For a non-tempered parameter with a positive presentation $q$, the theorem gives

$$
 (\exists Q,\ \mathrm{ProperPacket}(\mathrm{sectionValue}(q),Q))
 \quad\Longleftrightarrow\quad
 \mathrm{SectionLevels}(q)\ \land\ \mathrm{FlipSamples}(q).
$$

The proof passes the coordinates obtained by `comparison_iff` to `proper_matrix_samples`. Finiteness of the head tests is per block. The ordered orbital condition and the other hypotheses remain separate inputs.
