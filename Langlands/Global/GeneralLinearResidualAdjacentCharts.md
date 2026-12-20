# Adjacent swaps on a common inversion line

Let $P$ present the unnormalized archimedean intertwining integral for a
permutation $\sigma$. `IsCommonInversionLine` requires a parameter map
$s$ to satisfy $s_i(z)-s_j(z)=z$ for every inversion $(i,j)$ of
$\sigma$. There are no constraints on the other differences. This is the
condition one gets for a swap of two blocks after repeating their
parameters on the singleton slots.

`MeromorphicFamily.flatValue` transports a vector from parameter zero to
the source parameter, applies the value of the family, and transports
the result back to the target module at zero. `HasInversionLineGrowth`
requires every evaluation of the resulting compact picture at a fixed
compact element and a fixed Levi element to admit a strip quotient
extension from a right half-plane, for every such parameter map.

For an adjacent swap of singleton blocks over $\mathbb R$ or $\mathbb C$,
`real_adjacent_inversionLineGrowth` and `complex_adjacent_inversionLineGrowth`
prove this assertion for any unnormalized presentation with irreducible
admissible inducing blocks.

## Derivation

The proof uses the chart identities in `SingletonAdjacentIntegral` and
the scalar estimates in `GeneralLinearResidualRankOneCharts`. Each
singleton is described by character data. Thus the output Levi variable
contributes only a fixed product of characters. Flat transport preserves
the compact picture, and for sufficiently large $\Re z$ the evaluation
on the compact group is the defining swap integral. The argument of
the rank-one transform is $z$ translated by the difference of the two
character exponents.

Over the reals the restriction of the vector to block rotations is a
trigonometric polynomial. The angle integral formula and
`angleTransformAtZero_extension` give the claim. Over the complex numbers
restriction to the two-dimensional block gives a polynomial in unitary
matrix entries and their conjugates. The action of the negative identity
on this block gives the sign required by `polynomialTransform_extension`.
In both cases the scalar for the chosen Haar measure is independent of
$z$, so multiplication by it preserves the estimate.
