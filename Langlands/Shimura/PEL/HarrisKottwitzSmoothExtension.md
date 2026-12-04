# Smooth extension from the Harris norm-one section

A locally smooth compactly supported function on the norm-one
section extends to a real test function with the prescribed
positive split-centre covariance. The section smoothness condition
uses local extensions in the same real algebra coordinates as the
test-function definition.

A real linear functional taking the algebra identity to one reads
the multiplier from the product of the algebra coordinate and its
adjoint. Near a real point the multiplier is nonzero, so its
absolute value has smooth positive square root. Dividing by that
root gives the local section coordinates. A continuous restriction
of the centre character to the positive scalars is an exponential
in the logarithm coordinate. Multiplying the section extension by
this character yields the required smooth local model.

For a central character of an irreducible algebraic coefficient,
`TestFunction.ofNormOne_coefficientCharacter` takes continuity from
the coefficient action and reads the multiplier using the real part
of a diagonal matrix entry at the distinguished place.

The covariance is the one used by R. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §3, printed p. 658.
[Original article](https://doi.org/10.1007/BF02100620)
