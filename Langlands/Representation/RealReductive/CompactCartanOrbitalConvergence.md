# Absolute convergence from the constant compact Cartan estimate

`exists_integrable_sphericalXiWeight_compactCartan` uses the order-zero
seminorm estimate of `CompactCartanInvariantIntegralStatement` to find
a spherical Schwartz weight whose orbital integral is absolutely
convergent at every regular point of the compact Cartan \(\rho\)-cover.
The estimate selects finitely many Schwartz seminorms, and
`SchwartzWeightMajorants` supplies a monotone sequence of nonnegative
compactly supported tests uniformly bounded in those seminorms.

The Weyl formula in `CartanWeylIntegral` gives absolute convergence for
each test on a common full-Haar-measure set in the Cartan subgroup.
Its preimage in the \(\rho\)-cover is dense because Haar measure is
positive on open sets and the projection is open. At regular points of
this set, the modulus of the real-root sign is one. Nonnegativity of the
tests identifies the norm of the invariant integral with the integral
of the test multiplied by the norm of the Weyl denominator. The uniform
seminorm estimate and monotone convergence give the corresponding upper
bound for the integral of the weight multiplied by this denominator norm.

At any regular point, take a sequence of regular points from the dense
set converging to it. Continuity of the denominator, the conjugation
orbit map, and the spherical weight gives pointwise convergence of the
denominator-weighted integrands. Fatou's lemma preserves the finite
bound, and the denominator norm is positive at the limit point.
`integrable_schwartzOrbit_compactCartan` then uses the order-zero
Schwartz seminorm to dominate the norm of a Schwartz function by a
constant times this weight.
