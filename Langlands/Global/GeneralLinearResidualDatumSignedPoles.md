# The pole count with cancellation at equal inducing factors

For a cuspidal datum section and exponent $s$, `HasSignedContinuation`
requires a choice of `IsInversionContinuation` in every coroot chart for
positive block count, satisfying `HasEqualitySigns` near $s$ for the source
labels. This is an additional hypothesis on the continued coefficients.

Suppose `HasDatumPacketEvaluation` holds, $b>1$, and the real parts of $s$
are nonincreasing. Under `HasSignedContinuation`, `signed_pole_count` gives
$$
 b-1+2\,\#\mathrm{matchedEqualPairs}\le \#\mathrm{matchedUnitPairs}.
$$
The two counts use increasing pairs with the same source label and complex
difference zero and one, respectively. Consequently `speh_of_ordered_signs`
gives `HasResidualSpehShape` for the norm twists by $s$, by applying
`speh_of_matched_counts`.

The proof adapts the dimension argument of `ordered_pole_count`. Write
$q$ for the unit count and $m$ for twice the equality count. For the signed
segments, weight each coefficient by the Laplace transform factors.
`laplaceWeight_dilated_decay` at power zero preserves the global growth
bound. If $q-m$ (truncated at zero) is below the dimension of the plane,
`mem_concentrationGram_of_orbit` with the local estimate for the matching
sum gives concentration decay. The regular segment identity transports the
Gram entry to the moving planes at every scale.

Choose a wall multiplier removing the unmatched poles and nonzero at $s$.
`exists_gram_of_wallMultiplier` realizes the multiplied entries as a Gram
matrix still admitting the exact evaluation, contradicting
`not_mem_concentrationGram`. For the packet application, the zero sum and
equal ranks put both real and imaginary parts in the centre. The stabilizer
fixes the dilated real part, so `singleton_orbit_isometries` applies. The
initial pairing and the ordered path from the chosen continuation give the
required Gram identity on the far plane.
