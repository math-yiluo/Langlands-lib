# Relative imaginary Eisenstein packets in the original spectral coordinates

The standard parabolic family supplies the connected reductive group, the
minimal parabolic and the source parabolic. The statement takes the
Iwasawa coverages for the minimal and source parabolics at a maximal
compact, a closed matrix embedding of positive size and the smooth
archimedean structure with its differential commutator. It also takes a
root presentation of the source with the indicated monomorphisms, finite
relative Weyl group and splitness hypotheses. The inducing form is square
integrable. The supplied pointwise meromorphic Eisenstein continuation
agrees with the defining series in the sufficiently regular chamber and
has a holomorphy set containing all imaginary parameters.

Write \(\pi\) for `eisensteinRelativeParameterProjection` and \(e\) for the
real spectral coordinates. The family of smooth rational-invariant adelic
functions \(f(x)\) evaluates to \(E(i\pi e(x))\). The complex-linear packet
map sends a smooth compactly supported spectral test \(b\) to \(P(b)\).
For every enveloping operator \(u\) and every adelic point \(g\), the
Lebesgue integral of \(b(x)(u f(x))(g)\) is absolutely convergent and gives
\((uP(b))(g)\). Each \(P(b)\) is invariant under the positive split centre.
At norm-one points it agrees with the unprojected integral of
\(b(x)E(ie(x))(g)\). Given the order-zero wave-packet Siegel decay statement,
the result also gives rapid logarithmic decay, with the half-modulus factor,
on norm-one Siegel sets for every archimedean derivative word of \(P(b)\).

The proof applies the uniform growth theorem on the compact image of the
support of \(b\) under \(e^{-1}\pi e\). On that image the smooth family from
uniform growth equals the derivative-tempered family by injectivity of
evaluation. `uniformGrowthPacketCalculus` then produces a packet with
differentiation under the integral. Evaluation at the identity operator
shows linearity in \(b\). The relative-parameter restriction gives pointwise
split-centre invariance and equality with the original values on norm-one.
The spectral coordinates and the Lebesgue measure remain the same for
these comparisons.

For the derivative decay upgrade, the proof represents the unprojected
integral as a single-form wave packet by absorbing the factor
\((2\pi)^n\) into the coefficient for `spectralMeasure`. Its order-zero
Siegel estimate transfers to \(P(b)\) on norm-one. On a given weak Siegel
chamber with compact right factors, the norm of the differentiated
integral is bounded by the uniform half-modulus and logarithmic height
bound of the differentiated series times \(\int |b(x)|\,dx\).
`normOneSiegelDerivativeInterpolation` combines these bounds with the
order-zero decay and the split-centre invariance to obtain rapid decay
of each derivative word.

The parameter comparison uses the norm-one group, split-centre
decomposition and parameter twist in P. Delorme, *On the spectral
theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
journal pp. 5–6 and 9. The derivative estimates use Proposition 4.1
and the wave-packet decay of Proposition 5.4 and (5.2). The resulting
integral formula prepares the differentiations of Lemma 7.4,
pp. 31–32.
