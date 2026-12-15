# Haar comparison for extension by zero

`openProductTest` proves `OpenProductTestStatement`. Give the compact factor `L` its Haar probability measure. The product of the given Haar measure on `H` and this probability measure equals a positive scalar multiple of the pullback of the ambient measure along `j`, by `isMulLeftInvariant_eq_smul`. Use that same scalar to multiply `f` on the first coordinate, and extend by zero.

The image of `j` is an open subgroup and hence also closed. Inside it, continuity follows by transporting neighbourhoods along `j`. Outside it the extension is locally zero. Its support lies in the compact image of the product of the topological support of `f` with all of `L`. Multiplication by the second factor on either side preserves the image and leaves the first coordinate unchanged.

The integrand vanishes off the image, so the ambient integral can be computed against the pullback using `MeasurableEmbedding.map_comap` and `MeasurableEmbedding.integral_map`. Move the constant from the function to the measure to obtain integration against the product measure. Independence of the second coordinate and `integral_fun_fst` remove the probability factor.
