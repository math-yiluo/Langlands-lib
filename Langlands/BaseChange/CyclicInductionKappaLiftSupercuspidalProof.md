# Supercuspidality of κ-lifts for a trivial Galois stabilizer

`Langlands.BaseChange.cyclicInductionKappaLiftSupercuspidal` proves
`CyclicInductionKappaLiftSupercuspidalStatement` for cyclic extensions \(E/F\)
of degree \(d\), including ramified extensions. Suppose that \(\tau\) is
irreducible and supercuspidal on \(\mathrm{GL}_m(E)\) and has trivial Galois
stabilizer. Every irreducible admissible \(\kappa\)-lift \(\pi\) of \(\tau\)
to \(\mathrm{GL}_{md}(F)\) is then supercuspidal. This is the case \(d_1=1\)
of [Henniart and Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*](https://doi.org/10.1215/S0012-7094-95-07807-7),
Proposition 5.5, pp. 152–153.

## Temperedness before the comparison of L-factors

For square-integrable input, the proof first constructs a unitarizable generic
lift. `cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma` applies
the fundamental lemma at the auxiliary places. The resulting fibre trace
identity gives the spectral comparison by
`cyclicInductionDiscreteSeriesSpectralComparisonReduction`. Galois invariance
and nonvanishing of the discrete-series trace give the global comparison via
`cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral`. Regular transfer
applied to a test function with nonzero trace forces the comparison constant
to be nonzero. Its inverse gives the lift constant in
`cyclicInductionDiscreteSeriesLiftFromGlobalComparison`.

By uniqueness, any given irreducible lift is isomorphic to this generic
unitarizable lift. `cyclicInductionDiscreteSeriesTempered_of_elliptic` uses
`cyclicInductionKappaLiftElliptic` and `cyclicInductionKappaEllipticGenericTempered`
to deduce temperedness. This argument is independent of the self-pair identity.
`cyclicInductionKappaLiftSelfPairLFactor_of_globalization` then combines
temperedness with `cyclicInductionDiscreteSeriesWeakInductionGlobalization`
to obtain that identity.

## Where the stabilizer enters

`cyclicInductionKappaLiftSupercuspidal_of_inputs` twists both representations
by the same real power of the determinant norm so that the twist \(\tau_0\)
of \(\tau\) is square-integrable. The twist \(\pi_0\) of \(\pi\) is still a
lift, hence tempered. Write \(q_E=q_F^f\). The reciprocal polynomial \(P\)
of the Rankin–Selberg self-pair of \(\pi_0\) satisfies

\[
P(X)=\prod_{0\leq k<d}Q_k(X^f),
\]

where \(Q_k\) belongs to the pair of \(\tau_0\) and the contragredient of
its \(k\)-th Galois conjugate. By `RankinSelberg.localFieldSupercuspidalPairPoles`,
each \(Q_k(q_E)\) is nonzero and the root at \(1\) has multiplicity at most
one. A root at \(1\) requires an isomorphism with the conjugate. Untwisting
would give the same isomorphism for \(\tau\), so only \(k=0\) can contribute.
Since \(f>0\), substitution of \(X^f\) preserves the multiplicity at \(1\).
Thus \(P(q_F)\ne 0\) and the multiplicity at \(1\) is at most one.
`RankinSelberg.localFieldTemperedSelfPairSupercuspidality` makes \(\pi_0\)
supercuspidal, and undoing the twist proves the result for \(\pi\).
