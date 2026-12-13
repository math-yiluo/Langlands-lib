# Stable matching and products of linear forms

The passage to a product of relative groups in the comparison of Clozel
(1990), §6.1, pp. 282–285 requires an equality for arbitrary sums of
spherical tensors. `sphericalTensorExpansion` obtains such an expansion
for any nonempty finite index type by transporting the finite ordinal
expansion along an equivalence of index types.

`matching_prod_of_linear` starts with an equality between two sums of
products of character evaluations, valid for every tuple of parameters.
It replaces those evaluations by matching linear forms on a finite subset
of factors. For the inductive step, fix the other parameters. In each term,
the product over the remaining indices is a scalar. Summing the functions
at the chosen index with these scalar coefficients gives a pair on which
all character evaluations agree. The assumed matching of linear forms
therefore supplies the next replacement. The two sides can have different
expansions throughout.

`normSatakeLinear` evaluates the upper Satake transform at the pullback of
a base character along the torus norm. `matching_prod_of_core` applies the
linear argument to the two Satake transforms and the relative regular
fundamental lemma. It applies to any pair of linear forms that agree on
regular stably matching functions.
