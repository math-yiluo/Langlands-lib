# The Arthur line of a classical Weyl arrow

This module connects the normalizations in AGIKMS v3, §§1.7–1.8 and 2.1–2.3, to the local factors in the signed inversion calculation. The field of a reduced label and the pair of a dual weight play different roles. `PadicClassical.weightLine` uses the inverted reduced labels for its list of fields. Its two local factors are the products over the inverted positive **dual weights** with the twists prescribed by `blockExponent`.

`rootFields_factor` identifies the rank-one multiplier from the splitting with the expression in the extension constants of the inversion fields. Uniqueness in Fourier duality identifies the self-dual measures for each trace character. In the unitary case this applies to both the lower and upper fields. Mapping the reduced labels and taking the product gives `weightLine_weyl`. At zero in the factor variable the modified gamma quotient now gives `weightLine_scalar` by distributing products over division.

`arrowAt_analytic` proves analyticity of the representative multiplier at each parameter where the block coordinates are analytic. The block exponents are finite linear combinations of these coordinates. Composition with the analytic full epsilon values at the shifted half twist and multiplication by the constant inverse lambda product give the claim.

For a faithful frame with the specified signed matrix, standard target, relative Weyl element, nilradical weights and separating Levi partition, `weightLine_normalization` gives
\[
 \operatorname{arrowAt}(\tau(z))\,r_{w^{-1}Qw\mid P}(\tau(z))^{-1}
    = \operatorname{scalar}(\mathrm{weightLine},z)^{-1}.
\]
The source and target must belong to the standard family. The proof uses `padicArthurInversions` and cancels only the nonzero representative multiplier. The equality is pointwise with totalized division and supplies equality on punctured domains. It does not assert that evaluating a ratio at a singular point computes its analytic continuation. Identifying the weight pairs with those of a particular parameter and decomposing this line into maximal steps remain separate inputs.
