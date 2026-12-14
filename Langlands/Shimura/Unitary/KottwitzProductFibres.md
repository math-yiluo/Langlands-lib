# Stable fibres in common multiplier coordinates

This module derives the two fibre identifications for regular points in the relative product description of similitudes. The setting is Clozel (1990), §6.1, pp. 282–285 and Kottwitz (1986), §4, pp. 249–250.

`extendPoint` extends the coefficients of a local point to the Frobenius extension. `extension_component` checks componentwise base change by evaluating each matrix entry at every CM place. The resulting coefficient is the original entry tensored with one. `norm_component` transports the ordered norm through the extension equivalence and projection to a factor. Induction on the iterate of Frobenius identifies each term in the same order.

For `ordinary_fibre`, geometric regular conjugacy and conjugacy in all factors both amount to equality of multipliers and conjugacy of ambient units. For `norm_fibre`, the embedding of the extension in the geometric field restricts to the given base embedding. Apply the same two criteria to the extended point and the ordered norm, and use the component calculations. The multiplier of the ordered norm is the image of the scalar norm. Injectivity of the scalar embedding therefore recovers precisely the multiplier condition in each relative norm fibre.
