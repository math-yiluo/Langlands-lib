# Orbital estimates from the split part of a Cartan subgroup

Harish-Chandra uses the quotient by the split part \(H_R\) of a Cartan subgroup
in *Harmonic analysis on real reductive groups I* (1975), §8, p. 116 and
§17, p. 145.
`cartanSplitSubgroup` is the exponential of the self-adjoint directions
in the Cartan Lie algebra of the norm-one group. The polar decomposition
of the Cartan identifies \(H_R\) with the closed subset whose compact
coordinate is the identity. For connected real points the Cartan subgroup
is abelian, and the compact part surjects onto \(H_R\backslash H\).

For compatible measures on \(H_R\backslash {}^0G\) and \(H\backslash {}^0G\),
`exists_map_cartanSplitLeftQuotient` identifies the pushforward under the
quotient projection with the full-Cartan quotient measure times the mass
of \(H_R\backslash H\). This mass is finite by compactness, positive by the
nonzero compatible measure, and independent of the Cartan element.

The orbital integrand of a continuous function on the split quotient is
the pullback of the integrand on the full Cartan quotient.
`exists_cartanOrbitalIntegral_norm_split_factor` uses the pushforward
formula to compare absolute integrability and the integrals of the norm.
Multiplying both integrals by \(\lvert D(s)\rvert^{1/2}\) keeps the same
scalar for every Cartan parameter \(s\). A uniform bound on the split
quotient therefore gives a uniform bound on the full Cartan quotient for
the same weight.
