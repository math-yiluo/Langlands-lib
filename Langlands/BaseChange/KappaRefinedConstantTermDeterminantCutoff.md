# Block determinant cutoffs of refined weighted constant terms

`kappaRefinedConstantTermDeterminantCutoff` evaluates the refined weighted constant term of a cutoff test. The cutoff is the pullback of a set of coarse block determinant tuples, and this pullback is clopen. The result is the original constant-term value multiplied by the indicator at the tuple of determinants of the embedded inner Levi point.

The identity follows from the kernel in `kappaRefinedConstantTerm`. Each unipotent radical element has determinant one by `determinant_blockParabolic`, since its Levi projection is the identity. Multiplication by this radical element and conjugation by the compact factor preserve the determinant in each block. Thus the cutoff is constant throughout the integration. In the two indicator cases the integral either agrees with the original one or is zero.
