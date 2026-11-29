# Symmetric wave-packet translation from continuation and a local estimate

`WavePacketTranslationContinuationReductionStatement` implies the full
`WavePacketTranslationStatement` from four hypotheses.

- `LeviRestrictionCenterTransferStatement` supplies a common operator on the
  target Levi for the action of an ambient central element on the two normalized
  restrictions of Weyl-conjugate parabolics.
- `IntertwiningConstantTermDifferenceStatement` supplies the translation
  polynomials and their generic coprimality for isolating an intertwining term
  in the regular-region Eisenstein constant term.
- `IntertwiningInvertedRootCuspidalTestContinuationStatement` supplies
  continuations of the tested intertwining terms with poles along the inverted
  roots and agreement in the region defined by those roots.
- A local estimate supplies `LocalWavePacketNormBoundStatement` or
  `LocalWavePacketInnerProductStatement` from pointwise Eisenstein continuation,
  joint Eisenstein root-hyperplane control, and square-integrable intertwining
  expansions. This form allows a construction of the inner product by
  truncation to use those three conclusions.

The first three hypotheses use universe `0`, as does the number field in the
translation statement. The conclusion quantifies over the supplied presented
parabolics, maximal Iwasawa compact, measures, spectral coordinates, weights, and
Weyl maps. It keeps the supplied imaginary intertwining operators and input
Eisenstein continuations. For every right translate and positive error it gives
a smooth compact spectral family in the same symmetric space and new admissible
continuations whose packet sum approximates the translated sum in \(L^2\) on
the full Haar quotient \(G(F)\backslash G(\mathbb A)\).

## Proof

`wavePacketTranslationContinuationReduction` derives parabolic
Harish-Chandra finiteness from the Levi center restriction and the arithmetic
finiteness induction. Center restriction at the identity and conjugation
give a uniform center ideal after convolution. Parabolic finiteness then
gives a single finite span of square-integrable inducing forms for the
normalized convolutions on the imaginary axis.

Continuous cuspidal projection and the exponent decomposition give the
cuspidal projection decomposition. Together with uniform cuspidal
expansion and regular uniqueness, it supplies the cuspidal tests for
`eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests`. This
constructs function-valued continuation using the induced Harish-Chandra
equations. The regular comparison on standard presentations then gives
the functional equation.

Levi center transfer gives uniform automorphy for the convergent
intertwining operators, so parabolic finiteness gives their finite span.
The constant-term difference and Eisenstein continuation give weak
meromorphic continuation, which lifts to this finite span. The functional
equation and generic injectivity give the intertwining cocycle. Continued
adjunction and the root-hyperplane reduction through elementary
intertwining operators then give the imaginary-axis Gram identity and
the square-integrable expansions.

The continuation for inverted roots gives root control for the restricted
cuspidal tests. The Eisenstein root-hyperplane reductions turn this into
root control for the Eisenstein families, including joint control from
function-valued continuation. The local estimate applies to the resulting
pointwise continuation, joint root control and intertwining expansions.
In the inner-product case, `localWavePacketNormBoundReduction` uses the
expansions, imaginary-axis Gram identity and positivity of the inducing
Gram form to deduce the local norm bound.

`wavePacketTranslationNormBoundReduction` uses that bound for square
integrability and for imaginary-axis holomorphy. Finite normalized
convolution and the continued covariance identities identify each
left-finite convolution of the packet sum with a packet sum in the
supplied symmetric space, with the prescribed reciprocal Weyl-set weights.
Right Haar invariance and separation by these convolutions give one such
sum within the prescribed error of the right translate.

## Sources

The implication combines the following arguments in the Library's
normalization and approximation formulation.

- J. Arthur, *An introduction to the trace formula* (2005), §7, printed
  pp. 32–35 (volume PDF pp. 44–47), for the induced right action, covariance,
  and symmetry. The registered source is
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series* (2024), §§8.3–8.6, journal pp. 223–226 (PDF pp. 37–40), for the
  equations and tests, the constant-term difference, continuation and root
  control. The registered source is
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
  SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series* (2011), §2, pp. 311–312, for the half-modulus convention
  and imaginary unitarity, §3, Proposition 2, p. 314, for the packet inner
  product, and §8, Lemma 10 and Proposition 6, pp. 329–330, for the norm bound
  and its application to holomorphy (volume PDF pp. 320–321, 323, 338–339).
  The registered source is
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
