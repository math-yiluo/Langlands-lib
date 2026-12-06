# Transport of smooth forms on the normalized adelic level

The normalized real group has absolute multiplier one. Let \(S\) be its right
coset space by the multiplier-one subgroup, and let \(t_s\) be the chosen
representative of \(s\in S\). For a real element \(a\) in the normalized group,
the quotient relation gives \(t_{as}^{-1}a t_s\) in the multiplier-one subgroup.
`normalizedRealTransition` carries this element into the real unitary group
through the real chart isomorphism. The identity transition is one, and for
\(ab\) the transition is the product of those for \(a\) at \(bs\) and \(b\) at
\(s\). This follows by cancellation of \(t_{bs}\) in the product.

At level \(U\), a point consists of \(s\) and the finite right class \(yU\).
`normalizedTransport` applies a representation of the product of the real
unitary group and the rational similitude group to the unitary transition of
the normalized real diagonal and to the rational element itself. The
identity and product laws give linear transport between fibers. The transport
depends only on \(s\), so `normalizedTransportHecke` acts by the finite
right double-coset sum of `HarrisNormalizedLevelHecke`.

For rank \(r+1\) the real unitary group acts on the Harris negative ball of
complex dimension \(r\). `normalizedFormTransport` and
`normalizedClosedFormTransport` take the smooth and closed form representations
of `SmoothFormResolution`. The unitary factor acts on the ball by the
fractional action. The coefficients lie in a finite-dimensional normed
complex vector space \(W\) with compatible real scalars, and the rational
similitude group acts on \(W\) through the complex-linear representation
\(\tau\).
The resulting action retains the full real sign coset coordinate from
`HarrisNormalizedLevelSections`.
