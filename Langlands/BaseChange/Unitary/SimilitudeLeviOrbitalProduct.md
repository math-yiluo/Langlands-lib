# Orbital integration with a prescribed product normalization

Let a continuous group isomorphism from $H\times J$ to $G$ intertwine
the twists. Use product Haar on the ambient group. At a fixed element
of $G$ compare the given centralizer Haar, pushed into $G$, with the
transport of the two factor centralizer measures. Suppose the first is
$q$ times the second.

`OrbitalMeasuresAt.smul_quotient_eq_product` proves that $q$ times the
given quotient measure is the transported product of quotient measures.
The argument computes the pushforward of `twistedCentralizerProductMeasure`
by composing the subgroup maps and using `Measure.map_prod_map`. The closed
embedding of the full centralizer makes pushforward injective. The product
Weil formula `twistedOrbitProductMeasure_isCompatible` and the scaling
law `IsCompatible.smul_eq_smul` then give the quotient identity.

`OrbitalMeasuresAt.smul_integral_eq_slice` applies that identity to a test
integrable on the full orbit. By `twistedOrbitalIntegral_eq_slice`, the
orbital integral multiplied by $q$ is the orbital integral on $J$ of the
slice obtained by integrating on the $H$ orbit. This form allows a common
change of reference Haar in comparisons of ordinary and twisted fibres.
