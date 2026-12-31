# Extending the formal coordinates at prescribed points

The prescribed restrictions in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6 are conditions on sections over truncated discs. This module supplies a field extension argument for keeping the same restrictions while changing the charts. It uses the truncated series calculations in `Hitchin.LinearFlatJetEvaluation`.

## The extended formal disc

For a field map $K\to L$, `closed_of_factors` considers a morphism from the spectrum of $L[[t]]/(t^N)$ into an affine scheme. If both the projection to the original truncation and the structure map over $L$ factor through it, its map on global sections is surjective. Indeed `JetFlat.scalar_expansion` writes every truncated series as a sum of products of new scalars and old powers of the parameter. Lift each factor along the two given maps. Surjectivity proves the morphism is a closed immersion.

`extend_map` checks the compatibility of the two maps into the curve families by their projections. In `closed_truncation` the extended truncation factors through the pullback of the original closed immersion to the new curve fibre. This pullback is affine since its projection to the original truncated disc is affine. The two projections give the factorizations above. Composing the two closed immersions proves the required condition at every length. Thus `extend` is a formal disc and `point_extend` identifies its centre.

## Equality of jets in new charts

Along a tower of fields, `restrict_extend` identifies the maps of the final truncated disc to the curve family by comparing the scalar and curve projections. The coefficient maps of power series compose. In `jet_eq_extend`, the sections are both over the final field. The equivalence between jet tuples and restrictions converts the equality in the original charts into equality of restricted sections. Transport along the identified maps and apply the equivalence for the new charts. This proves equality without any compatibility hypothesis between the two chart systems.
