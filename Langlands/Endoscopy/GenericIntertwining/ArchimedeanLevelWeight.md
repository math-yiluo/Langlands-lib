# Convergence weight for the ambient lift

The induction-in-stages reduction of AGIKMS v3, Theorem 1.8.1, p. 27 and §§2.1–2.3, requires a common region for the two integrals before passing to normalized operators. This module derives that region in the smooth model for the Weyl integrals of §1.7, pp. 24–26.

Let $Q,S$ be pairs in the zero Levi $M$ of $P$ and $w:Q\to S$ a lift. Write $P[Q]$ for the refinement. `refinement_height` proves
$$
H_{P[Q]}(g)=(H_Q(g),0)\quad (g\in M)
$$
in the two split coordinates. Decompose $g$ into compact and inducing factors for $Q$. Write the Levi factor as a zero-Levi element times the split exponential. The compact, zero-Levi and radical factors map into the corresponding factors for the refinement, and the inner split exponential maps to the split exponential in the first coordinate. Uniqueness of the inducing Levi projection identifies the height.

The quotient equivalence sends a radical class to the class represented by its inclusion into the ambient group. The height formula and additivity of the half-sum of roots give `weight_quotientEquiv`. With measure preservation, `integrable_ambient_iff` identifies the convergence sets, with unrestricted outer exponent. `ambient_initial` transports an open neighborhood using the linear homeomorphism `refinementExponents`.

`refinementMultiplier` evaluates the inner multiplier on the first coordinate of the inverse exponent equivalence. `meromorphic_refinementMultiplier` adds the free outer coordinate, then uses the inverse equivalence to transport the meromorphy domain. The equality `refinementMultiplier_apply` gives exact scalar matching, the case handled by `OnLevels.of_refinementMultiplier`.

`OnLevels.of_byIntegral` takes the nonempty open cone supplied by the inner measure law and opposite representatives, uses the weight comparison for the ambient integral, then applies `OnLevels.of_integrals` and `OnLevels.normalize`. Matching of the scalar multipliers is needed on some nonempty open set. `comparison_of_level_integrals` specializes at imaginary inner and outer parameters. The normalized families are regular there by `ByIntegral`. The comparison in the Levi gives the same residual scalar in the full Whittaker equation by `OnLevels.comparison_of_stages`.

The result assumes the two normalized integral families, the inner comparison, unitary inducing data, admissibility of the transported ambient coefficient, the specified quotient and measure conditions, and compatible `JacquetStages` data for an outer cell of s-finite measure. It makes no convergence assumption on the outer Jacquet integrals at the imaginary point.
