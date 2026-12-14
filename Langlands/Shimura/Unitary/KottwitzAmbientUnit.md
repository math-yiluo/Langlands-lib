# Stable matching of the level indicators

The unit identity on the common multiplier chart is obtained by restricting the product of the relative unit identities. The normalization is the compact open unit of Kottwitz (1986, §4), in the similitude product setting of Clozel (1990, §6.1).

`levelIndicator` is the complex indicator of a compact open subgroup. In `unit_extension`, an isomorphism carrying the given level onto the intersection with the ambient level gives a compact open subgroup of the chart. Its indicator pulls back to the Hecke unit. The ambient indicator agrees on every level double coset through a chart point by bi-invariance, and its support lies in the double coset of the identity.

`ambient_unit` factors the two indicators as pure tensors. The product formula for stable linear functionals reduces the identity to `unramifiedSimilitudeRegularUnitFundamentalLemma` in each factor. `unit_matchingExtensions` applies this result to the common multiplier chart using the base and upper level equivalences.
