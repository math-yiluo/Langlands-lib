# Reduction of the prime-local determinant condition

Fix a geometric chart, an embedding of the geometric residue field in a field $k$ of characteristic $p$, and a completed order chart. For a CM embedding $i$, `cmPrimeEmbedding` extends `cmIntegralEmbedding` to the prime-local ring of integers. Every inverted integer has nonzero image in $k$, hence is a unit in the geometric integers. The extension agrees with the field embedding after inclusion into the geometric field.

The determinant polynomial of the prime-local datum maps under the distinguished complex embedding to the Hodge determinant. This follows from `determinant_map` and the characterization of `harrisReflexToCM`. The column formula `eval_hodge_columns` determines that polynomial since the complex field is infinite. Applying `orderFactor_pencil` to every factor and using injectivity on coefficients proves `map_determinant_integral`. The exponent at each embedding is the value of the Harris Hodge function there.

For any specialization to $k$ agreeing on the ring of integers with reduction at the distinguished embedding followed by the chosen residue embedding, uniqueness on the localization identifies the coefficient map. Reducing the integral identity and evaluating gives `eval_determinant_reduction` for every tuple of coefficients indexed by the order basis.
