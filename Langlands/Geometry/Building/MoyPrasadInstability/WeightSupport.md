# Integral cocharacter weights and their generic support

The coordinate-free differential of the universal point of the rank-one
split torus has finitely many coefficients. Restricting the action along a
cocharacter defines `AutomorphicAction.cocharacterCoefficients`. The
all-test weight equation for the coefficient of exponent \(n\) becomes the
weight equation for the power character \(t\mapsto t^n\) after identifying
the rank-one split torus with \(\mathbb G_m\).

`IntegralModel.weightCoeffs_lieMap` transports each pure integral weight by
`IntegralModel.lieMap_mem_weightSpace` and sums the resulting single weights
to identify the generic coefficients. The injective Lie map therefore
forces an integral coefficient to vanish whenever its generic coefficient
vanishes. For Proposition 13.6.7 of Kaletha–Prasad, the generic Lie vector
lies in the sum of the strictly positive weight spaces.
