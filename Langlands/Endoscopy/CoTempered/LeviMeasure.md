# Comparing the common-Levi and Weyl measures

In the standard operators used in AGIKMS, Theorem 6.5.1, Steps 1 and 2, one can first change the parabolic and then translate by the lift. The change of parabolic uses the common-Levi quotient. The left translation carries this quotient onto the one used in the Weyl integral.

`StandardIntegral.leviChart` sends a radical representative to the same representative in the quotient for the identity lift. This handles the difference between the original radical and its presentation as the radical conjugated by the identity. Composing with the conjugation homeomorphism gives the chart for the Weyl integral, as checked on representatives. `leviMeasure` is the pushforward by this first homeomorphism. Functoriality of pushforward gives `measure_eq`, and applying the inverse homeomorphism gives `leviMeasure_eq_iff`.

`realizes_levi` transports the smooth weak integral to this identity quotient. Its integrand on a representative $u$ at $g$ is $f(ug)$. For a closed source Levi the compact subgroups are cofinal in the required sense. Uniqueness of the smooth weak integral then identifies any operator realizing the same formula with the original same-Levi operator.

`MatchesMeasure` asks for the measure, the scalar factorization $s=\kappa c$, and an unscaled integral realizing the same-Levi entry after multiplication by $c$. `scaled` derives equality of the scaled maps. `IntegralData.weyl_value_of_measure` applies the comparison of continued families in `IntegralValue` when these data hold around the initial point. The translation factor must be entire and the given family meromorphic. No comparison at denominator zeros or computation of a self-dual mass is included.
