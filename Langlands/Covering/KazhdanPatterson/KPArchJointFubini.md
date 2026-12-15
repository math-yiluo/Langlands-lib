# Weighted substitutions under a product integral

`weightedEval p w f` evaluates a joint test at a tuple of substituted points and multiplies by the product of the local weights. This auxiliary construction models the pullback in `jointTransfer_assembly` and allows the Weyl factors to be included in the weights.

For a finite family of proper substitutions and continuous weights, the evaluation of a continuous compactly supported test is continuous. Its support lies in the preimage of the closed support under the product substitution, which is compact. Thus `integrable_weightedEval` gives integrability for a product measure finite on compact sets, with Hausdorff factors and the product Borel hypothesis.

`integral_weightedEval_eq` compares two such systems on nonempty spaces with sigma-finite measures. It assumes equality of the two weighted integrals in each coordinate for every fixed choice of the other arguments of the test. Split the product by the singleton coordinate and its complement, using the measure-preserving equivalence with the one-factor space on the singleton. Fubini then reduces the comparison for a single change to the assumed equality, since all other weights can be taken outside the inner integral. Induction on the finite set of changed coordinates proves the full equality. The compact support argument applies at every intermediate step.
