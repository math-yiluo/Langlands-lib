# From the uniform Eisenstein asymptotics to the wave-packet limit

`Langlands.Global.truncatedStandardWavePacketLimitReduction` proves
`TruncatedStandardWavePacketLimitReductionStatement`. It uses the
compact-uniform form of Proposition 1, the limit of the integrated main
terms, pointwise meromorphic continuation and joint root-hyperplane clearing
of Eisenstein series, and finite square-integrable intertwining expansions.
The proof retains the common compact subgroup from the uniform asymptotic
formula and uses its full-quotient orthogonal projection clause directly.

## Proof

Choose compatible Levi Haar measures, coordinates, and compactly supported
weights of integral one for all standard target parabolics. The standard
simple-coroot inequalities imply the regularity inequalities of the actual
parabolic root presentations. The comparison takes place on nonempty open
regions, obtained from the complementary fundamental weights. On such a
region the supplied family and the weighted sum of continued individual
series agree. `eisensteinFamily_regularOn_imaginarySupport` uses the joint
clearing and pointwise continuation hypotheses to carry continuity,
rational invariance and the central transformation law to the imaginary
support. `exists_allStandardWeightedIntertwiningExpansions` supplies the
finite expansions of each weighted family into every standard parabolic.

`wavePacketCentreCoordinates` gives the same norm-one Haar normalization
for the factorization of ambient Haar measure and the product chart of
the rational quotient. `wavePacketSpectralCoordinates` gives the central
and remaining coordinates for each parameter space. The two spectral
charts are independent, even for the same parabolic.
`wavePacketTruncatedIntegrands` commutes truncation and spectral integration
and writes the individual full-quotient integrands as norm-one integrands
times the central Fourier phase. It also proves continuity of the packets
on the quotient, hence measurability and boundedness on compact sets.

For equal central frequencies, the supports give a compact set of spectral
pairs. Transport it into the charts used to state the uniform Proposition 1
estimate. Equality of the central coordinates is precisely the condition
that the difference of the two restricted parameters lies in the real root
span. The finite coroot denominators are nonzero almost everywhere, so the
uniform error on this compact set gives an almost-everywhere bound by
`B * exp (-δ t)` on the ray with parameter `t • v₀`. Its integral tends to
zero. The third clause of the uniform asymptotic premise gives the joint
measurability and compact-uniform fibre `L²` bounds for each sufficiently
deep truncation. The majorants for those fibre bounds may depend on `t`.

`wavePacketApproximatePairingLimit` uses Plancherel on the central coordinates,
with scale `(2π)^m / ((2π)^n (2π)^n')`, and transfers the limit of the integrated
main term to the full-quotient pairing. In that application the all-standard
expansions define the terms of (18), while the supplied expansion into the
specified target parabolic gives the limit in (4). For the two diagonal
pairings one can use the all-standard expansion into the packet's own
parabolic on the right-hand side. The Fourier calculation yields eventual
square integrability, and convergence of the real parts of the diagonal
pairings yields the two eventual bounds on the squared norms.

## Consequence

`Langlands.Global.LocalWavePacketInnerProductFromStandardInputsStatement`
states that the same five inputs, together with
`TruncatedWavePacketStandardizationStatement`, imply the unchanged
`LocalWavePacketInnerProductStatement`. The theorem
`localWavePacketInnerProduct_of_standardInputs` composes the standard limit
with that transport, `localWavePacketSectionSomeCompact_of_limit`, and
`localWavePacketSomeCompactChange`. The first limit-to-pairing step uses
the orthogonal projections as in Lemma 9; the compact-change step returns
to the maximal compact subgroup supplied by the original statement.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), pp. 309–331.
  §2, p. 312 gives the working hypotheses on holomorphic families;
  §3, pp. 313–314 gives Proposition 1, (2), and Proposition 2, (4);
  Lemma 9, p. 327 and §8, p. 328 give the reduction by truncation and
  the Fourier calculation with (18). In the volume PDF these are
  pp. 321–323 and 336–337.
- J. Arthur, *A trace formula for reductive groups II: applications of a
  truncation operator*, Compositio Math. 40 (1980), pp. 87–121,
  Lemma 1.4, pp. 95–96 (PDF pp. 10–11), for the compact-parameter bound
  underlying the fibre estimates used in the uniform asymptotic premise.
