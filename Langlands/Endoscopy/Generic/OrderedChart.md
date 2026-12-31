# Ordered orbital tests in packet table coordinates

`Langlands.Endoscopy.Generic.OrderedChartStatement` relates two formulations of
the group matching used for the regular coefficient comparison of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.3, pp. 184–185. This is an internal change of coordinates for that
argument.

Fix a table place and a family of classical packets containing the source
parameter and the two keys chosen by the component at that place. Use the
given product data for the factors. Assume `TableChart.Realizes` at all three
groups, with a specified source Whittaker datum and the reference data at
the factors. Write $\beta$ for the source chart isomorphism to the identity
component and use the ordered pair of factor chart isomorphisms at the target.
Then the transfer equation on the lifted source test $f$ and the product test
of $s$ is equivalent to `TablePlace.chartMatches` on $f\circ\beta^{-1}$ and
$s$.

For the second conclusion take three germ models and an external tensor
expansion on the factors. Suppose the source action agrees through $\beta$
and the source chart in the table has the same domain as the germ chart $e$
and agrees there with $\beta\circ e$. The ordered orbital tests
[`TensorTests`](../Tempered/OrderedCriterionStatement.md) for the table Haar
measure and `chartMatches` imply those for the connected source model with
its own measure and the lifted matching equation. The distinguished orbit,
function of regular coefficients and factor models stay fixed. The statement
does not assert existence of the original orbital tests.
