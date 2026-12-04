# Averaging a factor over the adelic radical

The theorem `ParabolicIwasawaMeasure.integrable_and_integral_mul_conj_radicalAverage`
gives the radical-averaging step in the mixed truncation pairing used by Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
§5.2, p.320. If the first factor is invariant under the adelic radical and the
pairing is absolutely integrable on the rational parabolic quotient, averaging
the second factor along the radical preserves both integrability and the integral.

The proof uses `map_iwasawaDiscreteProduct` to pull the quotient measure back
to a radical fundamental domain, a Levi fundamental domain with inverse
modulus density, and the compact subgroup. It uses left invariance to evaluate
each quotient integrand on the product representatives. Fubini integrates in
the radical coordinate, where the first factor is constant. The radical
measure has mass one, so transporting the averaged product back with the same
quotient formula gives the asserted equality.
