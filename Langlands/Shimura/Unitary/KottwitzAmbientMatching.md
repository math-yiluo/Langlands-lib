# Restriction of regular matching to the Kottwitz chart

`MatchingExtensions` asks for spherical extensions to the ambient products of the two test functions in chart coordinates, with the regular stable identity there. It is an intermediate condition for the regular comparison of Kottwitz (1986, §4) and Clozel (1990, §6.1).

`regular_of_matchingExtensions` pulls finite systems of conjugacy representatives back along the chart isomorphisms. The level comparisons make the pushed Haar measures assign volume one to the chart levels. For any prescribed tangent volume it chooses a reference measure realizing that volume and uses `ordinary_transport` and `twisted_transport` at the two systems of representatives. The restriction theorem `chart_matching` gives integrability and equality of the unsigned sums for the original functions. The sign reduction `UnsignedRegularMatching.regular` gives the full matching statement, including vanishing on non-norm classes.
