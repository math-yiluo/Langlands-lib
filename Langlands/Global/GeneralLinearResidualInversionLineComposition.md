# Growth under composition of archimedean intertwining integrals

`real_singleton_inversionLineGrowth` and `complex_singleton_inversionLineGrowth`
treat any permutation of irreducible admissible singleton blocks over the
respective field. For an unnormalized presentation and a parameter family
$s(z)$ with $s_i(z)-s_j(z)=z$ on every inversion, every compact evaluation of
its flat value on a fixed vector has a strip quotient extension. No regularity
of the parameter family is imposed. The quotient agrees with the evaluation
sufficiently far to the right in the sense of `HasStripQuotientExtension`.

## Finite expansion

`HasStripQuotientExpansion` means that a vector family can be written as
$u(z)=\sum_{i=1}^d c_i(z) w_i$ with fixed vectors and each coefficient
admitting a strip quotient extension. This definition packages the consequence
of admissibility needed to apply a second intertwiner.
`HasInversionLineGrowth.exists_sum` uses
`exists_finiteDimensional_compactRestriction_family` for the maps given by
the values of the presentation. Flat transport preserves compact restriction,
so all the compact charts of the output lie in one finite-dimensional space.
Uncurrying makes them functions on the product of the compact group and Levi.
`exists_evaluationCoordinates` expands each function using its own values
at fixed points as coefficients. A linear left inverse of compact restriction
in these coordinates gives the vector expansion.

## Reduced products

`IsCommonInversionLine.split` applies the inversion set formula for a
length-additive product $\tau\sigma$. The line for the second factor is the
permuted line $\sigma s(z)$. For `HasInversionLineGrowth.comp` take the maximum
of the three convergence bounds. In this half-plane the product presentation
supplies absolute convergence, and `IsIntertwiningIntegral.compPermuted`
identifies its value by Fubini and uniqueness. The two flat transports in
the middle cancel by injectivity of compact restriction. Evaluating the
second factor on the preceding finite expansion now requires only sums and
products of scalar strip quotients.

For the identity permutation the integral reduces to the input vector.
For every other permutation a descent gives a right adjacent transposition
which decreases the inversion count by one. The principal series presentation
existence theorems provide both factors, and the adjacent estimates from
`GeneralLinearResidualAdjacentCharts` start the induction on inversion count.
