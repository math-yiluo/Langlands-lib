# Ambient unit conjugacy in a common multiplier chart

This module handles the conjugacy step in the regular product comparison of Clozel §6.1, pp. 282–285. It uses two descriptions of the same condition on two points over a field. Their multipliers agree and their underlying units are conjugate.

`SimilitudeProduct.components_stable_iff` identifies this condition with stable conjugacy in every relative factor when the diagonal map on scalar units is injective. A tuple of ambient conjugators lifts under the equivalence of unit groups. Conversely one ambient conjugator gives every component conjugator.

`descent_of_conjugacy` applies the tensor tower argument of `HarrisKottwitzStableLocalUnits` to an arbitrary field embedding. Multipliers agree after extension, hence already over the original field. The geometric conjugator gives an intertwining unit in the tensor extension. Unit conjugacy descends by `isConj_of_isConj_tensorProduct` for a finite-dimensional algebra over an infinite field.

For `geometric_conjugacy_iff`, the first point has separable characteristic polynomials in all geometric components. Given an ambient conjugator, each geometric matrix projection preserves conjugacy and thus the characteristic polynomial. Equality of multipliers and the geometric regular conjugator theorem now supply a conjugator in the geometric similitude group.
