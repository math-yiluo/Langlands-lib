# Integration of archimedean smooth slices

`PlotSmoothIntegralStatement` concerns a measurable family of smooth functions on the infinite adelic group. It assumes measurability of their enveloping derivatives at each point and local integrable bounds, uniform in the infinite variable. It gives a smooth integral whose enveloping derivatives are the integrals of the corresponding derivatives. The identity operator recovers the integral of the original family.

The proof uses `contMDiff_integral_of_dominated_invariantDerivatives` with the enveloping algebra as the index set. Differentiation in a real Lie algebra direction changes the index by left multiplication by the corresponding generator. Linearity of integration makes the resulting family of integrals linear in the index. Tensor induction extends covariance to complexified Lie algebra directions, and tensor algebra induction extends it to all enveloping operators.
