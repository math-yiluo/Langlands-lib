# Surjectivity from the source wave-packet inputs

`Langlands.HarishChandraSchwartz.rationalSourceSynthesisSurjectivityReduction`
proves `RationalSourceSynthesisSurjectivityReductionStatement`. It proves
surjectivity of the synthesis map from invariant spectral families to the
Schwartz space at the compact, normalized measures and closed matrix height
quantified over in the statement.

The proof uses `synthesisSurjectivity_iff_smoothSections_and_injectivity`,
which implements VIII.1.1 using the inverse identity of VII.2.5 and the
Weyl covariance of VII.1.4. The special vertex supplies `IsSourceCompactAt`,
and equality with `sourceQuotientHaar` supplies the mass-one normalization
on each split-central quotient. The proof obtains the square-integrable
weight at the given height from `rationalXiSquareIntegrable_of_upperBound`
and `rationalXiUpperBound`, and tempered coefficients from
`temperedInductionAt`. It takes the inverse identity from
`rationalSourceSynthesisHypotheses`, uses `rationalSemistandardDensitySign`
for nonnegativity and dense positivity of the density, and obtains covariance
from `rationalSemistandardFourierCovariance_of_fiberTransport` and
`rationalSemistandardFourierFiberTransport`.

`rationalSourceRank_of_synthesisInputs` supplies orbit finiteness and
Fourier injectivity below every relative rank bound. With the bound one
above the ambient rank, its injectivity conclusion applies at the given
compact, measures and height. For orbit finiteness on the Levis,
`allLeviOrbitFiniteness_of_allRanks` applies the bound one above the rank of
each closed Levi model using its inherited maximal split torus.

For each Schwartz function, `rationalSemistandardFourierFamilySmoothness`
and the analytic inputs from `fourierAnalyticAt` give smoothness on each
orbit as in VII.1.3. As in VIII.1.3, the support is contained in the set of
indices admitting fixed vectors at a compact open level of the function.
`finite_rationalSemistandardThetaFixed` proves this set finite using
finiteness of the semistandard indices, the normal-level fixed-vector
comparison from the factorization \(G=PK\), and orbit finiteness on each
Levi. The proof obtains finite support via
`rationalSemistandardFourierFiniteSupport_of_fixedFinite` and assembles
the smooth family with `rationalSemistandardFourierThetaSmoothFamily`.
This family and Fourier injectivity give the surjectivity conclusion.

The source proves VIII.1.1 after VIII.1.2 in VIII.5. It uses finite support
to assemble the Fourier family \(\psi_f\), then applies VII.2.5 and the
cuspidal separation argument of VIII.4.2 to show that
\(f-\kappa(\psi_f) = 0\). The Lean proof uses the rank-indexed injectivity
conclusion to perform this last step through the surjectivity equivalence.

The retained source `waldspurger-2003-plancherel` has SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
The relevant passages are VII.1.3–4, VII.2.5, VIII.1.1–3 and VIII.5,
printed pp. 316–317, 320–321 and 331–332.
[Waldspurger (2003)](https://doi.org/10.1017/S1474748003000082)
