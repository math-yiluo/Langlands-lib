# Unfolding proper parabolic terms on a norm-one quotient

The theorem `integrable_periodize_normOne_and_integral_eq_zero` integrates a
rational coset sum on the norm-one group. It takes an invariant measurable
function on the adelic group, an absolute bound at one representative of
each rational coset, and vanishing of the normalized radical average on the
norm-one group. The result gives integrability and zero integral of the
coset sum with the canonical quotient Haar measure.

The proof pulls the smaller rational subgroup back to the norm-one group.
The product formula puts the original rational coset representatives in
that group. Rational translation reindexes the absolute sum, so the bound
applies on the entire strict fundamental domain of the larger subgroup.
Finite quotient mass then gives the finite lower integral required by
`EisensteinConstantTerm.integral_unfold`. The translated domains form a
fundamental domain of the smaller subgroup. The proof transfers its
integral to the chosen domain and uses `setIntegral_normOneCompactAverage`
to show that it vanishes. The periodization is measurable and rationally
invariant, which transfers both conclusions to the norm-one quotient.

This is the unfolding and radical integration in the proof of Arthur,
*An introduction to the trace formula* (2005), Proposition 13.1(c), p. 69
(volume PDF p. 81), registered as
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. There the sum over
\(P(F)\backslash G(F)\) is unfolded to an integral over
\(P(F)\backslash G(\mathbb A)^1\), and the integral over
\(N_P(F)\backslash N_P(\mathbb A)\) is taken inside. The same calculation
is the proof of Arthur, *A trace formula for reductive groups II* (1980),
Lemma 1.3, p. 92 (PDF p. 7), registered as
`arthur-1980-trace-formula-reductive-groups-II`. Both sources pair a locally
bounded or slowly increasing function with a compactly supported or rapidly
decreasing one, and the unfolded integral then converges absolutely.

The theorem adapts this calculation to a periodization on the norm-one
quotient. Absolute convergence comes from the bound on the absolute coset
sum at one representative of each quotient point and from the finite mass
of the quotient. The conclusion is that the periodization is integrable,
and that its integral vanishes when the normalized radical average does.
In the application the periodized function is one proper term of a
truncation, with a cutoff and a measurable test.
