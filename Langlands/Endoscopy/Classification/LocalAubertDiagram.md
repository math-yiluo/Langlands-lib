# A common diagram for the two co-tempered character relations

This is an internal reduction for AGIKMS, §§4.3 and 5.4, especially the proof of Theorem 5.4.1. It treats a positive-degree parameter. The point of the construction is to keep the same packet, duality, field models and GL comparison through the two transfers.

## Arthur row and sign

`PacketTable.ParameterCharts` specifies a row context over the star place, its lift and extension compatibility, a rational matching datum over the base field and the charts for the original tempered parameter and its swap. The charts identify the connected groups and realize both GL rows in common coordinates. The chart hypotheses include second countability at the two keys.

`ParameterCharts.change` reads the change of GL coordinates from those charts. Given a presentation of the packet and a comparison of infinitesimal weights, `measured` selects one witness of `Swap.measured_parameter` using `columnWeyl`. This proves preservation of Haar measure and matching, and detection of the scalar `I.beta (B.P x).blocks` for that very witness. The sign calculation uses the tempered parameter as a single Arthur row. It does not require detection as an extra hypothesis.

## Principal and ordered cuts

`ParameterCharts.Rays` is an **input** about the cuts of the selected comparison. It uses the rational rows from the factors of the charted matching, with the representatives chosen by `MatchingData.ofFactors`. The ordinary rows come from the ordered cut at the identity and its relabeling. `geometry` derives the common parity from the field models, reduces positive total degree to positivity of the single summand and applies `MeasuredComparison.geometry_of_charted` using the specified cut Levis, reductivity of the ordinary Levis and these rays.

`LocalSystem.geometric_of_diagram` uses `fieldExchange` and `OrderedData.of_catalog` with the given twists, catalog choices, ordered inputs and original rows. It applies `geometric_of_measured` with `normIncidence`, `normFamily`, `deepLifts` and `principalJacquet`. Both the ambient induction input and ordinary Levi charts at zero come from `Z 0`. The result identifies the family and comparison of the resulting `GeometricData` with those fixed above. Under assignment and Hypothesis 5.1.1 it gives the prescribed pairing, row and point character identities, multiplicity freedom and the two point comparisons.

The construction is conditional. In addition to the geometric operators, sign data and coordinates it needs the principal coset implication, the chart and weight data, ordered inputs, twist and catalog data, the cut models, Levi reductivity and rational rays. It does not construct the measured ordered orbits or the rays, or establish assignment. No application of Hypothesis 4.4.2 occurs.
