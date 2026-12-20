# Strip quotients for arbitrary archimedean blocks

`real_inversionLineGrowth` and `complex_inversionLineGrowth` prove the common
inversion line estimate for any unnormalized presentation of a standard
intertwining operator between inductions of irreducible admissible blocks.
The Haar measure is arbitrary. Every flat compact evaluation has a strip
quotient extension along any family in which all inverted parameter
differences equal the same complex variable.

## Descent in the compact picture

`IsSingletonFlatQuotient P R` records a surjective linear map $L$ on source
vectors and a linear map $M$ on targets, all taken at parameter zero. On a
cone where each inverted difference has sufficiently large real part, the
flat values satisfy

$$R(t)L=M P(\widetilde t).$$

Here $\widetilde t$ repeats each block parameter once per coordinate.
The inversion formula for the refined permutation shows that this operation
preserves common inversion lines. `IsSingletonFlatQuotient.growth` lifts a
fixed vector by $L$ and applies `HasInversionLineGrowth.exists_sum` to the
refined operator. Each coefficient in the resulting expansion is multiplied
by a constant obtained by evaluating $M$ on a fixed vector. The resulting
strip quotient agrees on a right half-plane with the desired evaluation.

## Realizing the quotient

`IsLeviQuotient.flatTransport_comm` expresses the shift identity of
`LeviQuotientShift` using the uniqueness of the vector with a given compact
restriction. `isSingletonFlatQuotient_of_majorants` uses this on both sides
of the intertwiner. As in the integral argument of `LeviNormalizedDescent`,
the refined integral is identified with the integral in block inversion
coordinates. The largest length of the derivative words in the distribution
selects one bound for the Levi majorants. On the common cone of convergence,
`leviDistributionTransform_intertwining` passes the distribution through the
integral and permutes it. Transport to zero now gives the equation above.

The distributional realizations of the individual blocks, the induced
quotients, and the character bounds for the majorants are assembled as in
`InversionDenominatorTransfer`. Applying the real and complex principal series
results of `GeneralLinearResidualInversionLineComposition` gives the two
block estimates. The argument uses the quotient equality only on the cone.
