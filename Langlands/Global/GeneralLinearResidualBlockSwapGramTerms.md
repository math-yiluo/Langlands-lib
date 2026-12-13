# The two-block Gram terms

The compact-height Gram identity of the standard parabolic family expresses
the packet pairing as a sum over matching Weyl classes. For the block swap,
`blockSwapWeylDirection` is the evaluation of the real Weyl transport of the
centred first block character on the target relative coroots. Tensor
induction proves that transport commutes with complexification. Thus the
target evaluations of the transported complex parameter are the real
direction values times the complex variable on the spectral line.

`blockSwapGramIntegrand_eq_contourWeight` uses this calculation and the
comparison of the Levi pairings to express the block-swap integrand as the
conjugate of the product of the entire height weight and the line pairing.
The real direction is the one needed for the strip decay of the height weight.

For equal block sizes, `blockSwapIdentityIntertwiningOperator_eq` evaluates
the other matching term. A lift of the identity class is a rational point
of the split torus centralizer, hence a rational point of the source Levi.
Changing the representative to the identity preserves the operator on
invariant sections. The identity operator formula then returns the inducing
section for every parameter.

These are the two-block terms of the Weyl sum used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.2.
