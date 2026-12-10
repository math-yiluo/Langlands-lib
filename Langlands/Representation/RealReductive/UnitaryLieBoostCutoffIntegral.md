# Radial integration of a cone-trace cutoff

The measure `unitaryLieBoostHaar` is the pushforward of the product of the
flat rectangular measures and the supplied compact-factor measures under
`unitaryLieBoostProduct`. If the torus angles have the prescribed
signature signs, all weights \(w_{i,ab}=2(\theta_{i,a}-\theta_{i,b})\)
in the rectangular blocks are positive.

Both formulas take a finite Borel measure on every compact factor.
The integrand of a cone-trace test is independent of the compact factors,
so these factors contribute their total masses. In each rectangular
coordinate the pushforward under \(B_{i,ab}\mapsto w_{i,ab}|B_{i,ab}|^2\)
has density \(\pi/w_{i,ab}\) on the positive half-line. The product
pushforward, regrouped by the set of rectangular entries across all
factors, is Lebesgue measure on a positive orthant times the product of
the compact masses and all the radial densities.

The conjugated diagonal lies in the positive cone. For a test equal there
to a continuous scalar function of the cone trace,
`unitaryLieTorusOrbitGroupIntegral` with measure `unitaryLieBoostHaar` is
the scalar orthant profile at the diagonal trace times the pushforward
constant. The equality uses Mathlib's Bochner integral, which assigns
zero to a nonintegrable function. If the scalar function vanishes above a
finite threshold, its evaluation on the diagonal trace plus the sum of
the orthant coordinates has bounded support on the orthant. The
pushforward formula then gives integrability on both sides. The formula
uses the empty-product convention when there are no rectangular entries.
