# Absolute convergence of wave-packet pairings on the norm-one quotient

Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426
(2023), 109107, uses the rapid Siegel decay of wave packets in (5.2) and
Proposition 5.4 (journal pp. 20–21) to define the pairing in Lemma 7.4
(pp. 31–32). The bound for the test form comes from Proposition 3.5
(p. 12), and the Siegel majorant is integrable by the estimate in
(2.5), p. 7. This module gives the absolute convergence at the unit
central translate for a logarithmically square-integrable test, as used
in the passage to the limit in Lemma 7.5.

## Statement

`WavePacketNormOnePairingIntegrabilityStatement` assumes
`WavePacketSiegelDecayStatement`. Let `F` be a number field and `G` an
affine group scheme locally of finite type over `F`, with connected
reductivity supplied by a compatible `StandardParabolicFamily`. The
compact subgroup `K` is maximal and has Iwasawa coverage for the minimum
parabolic of the family. The statement takes the closed matrix embedding
`rho`, the smoothness datum `hsmooth` of relative dimension `d`, and the
adelic differential commutator `hcalc`. Let `Θ` satisfy `IsWavePacket`
for these data, so it has a compactly supported smooth spectral
presentation with a finite family of square-integrable inducing forms
for one parabolic. Let `Φ` satisfy
`IsLogSquareIntegrableAutomorphicForm`. The latter combines automorphy
for the archimedean part of `K`, a unitary positive split-central
character, and square integrability of the form divided by a power of
the quotient logarithmic height on `G(F) \ G(𝔸)` for its quotient Haar
measure.

The function \(q \mapsto \Theta(\dot q)\overline{\Phi(\dot q)}\) is
integrable on `NormOneRationalQuotient F G`, the left quotient
`G(F) \ G(𝔸)¹`, for `normOneRationalQuotientHaarMeasure F G`.
Here \(\dot q\) is `Quotient.out q` in the norm-one adelic group.
Left rational invariance makes the integrand independent of the chosen
representative.

`StandardParabolicFamily.integrable_normOneSingleWavePacketPairing`
uses the same group, compact, matrix and differential data. It takes
a standard index `J` with Iwasawa coverage for `P_J`, a root presentation
`r` with monomorphism instances for the maximal split torus map into
`G` and the split-component map into that torus, and a finite relative
Weyl group instance,
and witnesses that the two tori are split. It also takes a
square-integrable inducing form for `P_J` and an Eisenstein continuation
`E` of its series. For each adelic point the evaluation of `E` is
meromorphic in complex linear coordinates on the entire parameter
space, with a common holomorphy domain containing all imaginary
parameters. The evaluations agree with the Eisenstein series on the
`r`-regular chamber above some threshold.
In a real linear chart `e` from `ℝⁿ` to the real character parameter
space of `P_J`, take any smooth compactly supported complex coefficient
`β`. The theorem gives the same integrability conclusion for the
packet \(\Theta(g)=\int_{\mathbb R^n}\beta(x)E(i e(x),g)\,dx\), using
Lebesgue measure `volume`.

## Proof

`wavePacketNormOnePairingIntegrability` takes the Siegel data and decay
exponent \(e_0\) supplied by `normOneSiegelDecayIntegrability`.
On those Siegel points let \(\delta(a)\) be `siegelModulus` of the
torus coordinate and \(\sigma(g)\) be `adelicLogHeight` of the
adelic point. Applying `logSquareIntegrableSiegelDerivativeBounds` to
the empty derivative word gives a bound for \(|\Phi(g)|\) by a constant
times \(\sqrt{\delta(a)}\,\sigma(g)^m\). The packet hypothesis gives a
bound for \(|\Theta(g)|\) by a constant times
\(\sqrt{\delta(a)}/\sigma(g)^{m+e_0}\). Multiplication gives a constant
times \(\delta(a)/\sigma(g)^{e_0}\), since \(\sigma(g)\) is positive and
the modulus is nonnegative. Dividing the norm of the product by a
positive constant larger than its bound coefficient puts it under the
integrable Siegel majorant. The proof multiplies the finite lower
integral by the same constant to obtain finiteness of the norm integral.
Both functions are continuous and left rationally invariant, so their
product with conjugation descends to a continuous function on the
norm-one quotient. This gives the strong measurability required for
Bochner integrability.

The single-form theorem uses coefficient \((2\pi)^n\beta\) to absorb
the factor \((2\pi)^{-n}\) in `spectralMeasure n`. That coefficient
remains smooth with compact support. The resulting equality identifies
the Lebesgue integral with the one-form packet in the Library
normalization. `IsSingleFormWavePacket.isWavePacket` then supplies the
packet hypothesis.
