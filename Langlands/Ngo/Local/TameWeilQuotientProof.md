# Proof of the tame quotient for fixed Weil points

The generic map from the normalization has a right inverse given by tensoring the pullback. By injectivity, these two maps are inverse. `weilPull_bijective` transports this to fixed Weil points by the tensor base change and cover map lemmas.

In `tameWeilQuotient`, equality of two Galois actions implies equality of the associated translates of the chosen point. Distinctness of translates then shows that the character action factors through the Galois group. `fixedWeilDescent` identifies the image of generic evaluation with the intersection defining `inertiaTorus`. Composing the resulting surjection with the map of `tameCanonical` proves surjectivity and the formula for every coordinate and generator. Any two such maps agree since every coinvariant has a lattice representative.

For the kernel, injectivity of generic evaluation and surjectivity of generic pullback allow equality of the two generic restrictions to be tested after branch evaluation. On an integral section the field character is the inclusion of `branchUnits`, by compatibility of $r$ and $x$. Its specialization is the residue of these units by `tameBranchReduction`.

Suppose the image in coinvariants vanishes. The kernel criterion of `tameCanonical` gives an integral character with neutral residue. Its field values are integral, so the integral part of `fixedWeilDescent` supplies a normalized section with these field values. Each integral unit is determined by its value in $L$, hence this section has the prescribed residue. Conversely, a normalized section with the required generic restriction and neutral evaluation supplies the integral character and the fixed residue in that same kernel criterion.
