# Siegel-set decay of square-integrable inducing forms on the Levi

`squareIntegrableInducedFormSiegelDecay` proves
`SquareIntegrableInducedFormSiegelDecayStatement`. Let `G` be connected
reductive over a number field with a compatible standard parabolic family
and a closed matrix embedding. The theorem applies to every maximal
compact `K` satisfying `P₀(𝔸) K = G(𝔸)` and every square-integrable
inducing form for `K` along `P_J`. For each algebraic Siegel setup of
the Levi, its compact factors, chamber threshold and compact right
factor define the Siegel set. For each nonnegative integer `n`, the
norm of the form at `ι(x) k` is bounded by a constant times the square
root of the Levi Siegel modulus at the torus coordinate divided by the
`n`th power of the Levi logarithmic height. The estimate is uniform
for `k ∈ K` and norm-one `x` in that Siegel set.

The module first proves the ambient estimate
`squareIntegrableInducedFormAmbientDecay`, of type
`SquareIntegrableInducedFormAmbientDecayStatement`. Its inputs are
`squareIntegrableInducedFormSiegelGrowth` for the form and its first
orbit derivatives, `squareIntegrableInducedFormRelativeWeakTermVanishing`
and `relativeMaximalRemainderDecay`. They are combined by
`StandardParabolicFamily.hasSiegelLogDecayAlongLevi_of_weakTermVanishing`.
The third input turns the chamber growth of the first orbit derivatives
into a weighted one-root bound for the difference between the form and
its ordinary constant term along each relative maximal parabolic
`P_{J ∖ α}`, `α ∈ J`.

The first two inputs are obtained as follows. The compact local square
bounds and folding into the norm-one rational
Levi quotient give ambient chamber growth for the form and its first
orbit derivatives. Along a fundamental positive ray of a selected Levi
root, the compact translate used in the local square bound escapes to
large quotient height. The resulting normalized form values tend to zero.
The first derivative bounds give a one-root gain for the difference from
the ordinary relative maximal constant term, so that this remainder also
tends to zero along the normalized ray. The ordinary constant term then
has the same vanishing limit. The finite normalized exponent expansion
forces every nonzero summand to have character norm strictly below one
at the ray step. This gives vanishing of the weak constant term along
each relative maximal parabolic.

The combining step uses the largest positive selected root logarithm.
The complementary root logarithms are bounded on the chamber in question.
The ordinary constant term and its remainder give an exponential gain in
the largest logarithm, which absorbs every fixed power of logarithmic
height. When all selected logarithms are nonpositive, chamber growth
suffices because the logarithmic height is bounded on the torus region.

The reduction `squareIntegrableInducedFormSiegelDecay_of_ambientDecay`
restricts this estimate to the norm-one Levi. Split-component covariance
matches the Levi and ambient half moduli. Compact factors in the Levi
Siegel set and the right variable `k` enter the compact family in the
ambient estimate. `siegelSetupConjugacy` transports the bound to the given
Levi setup using rational Levi invariance and the change of logarithmic
height under a fixed rational translate. For a closed embedding into
zero-dimensional matrices the adelic group is trivial, and the reduction
proves the bound directly.

## Relation to the sources

Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
109107, §3.4, states the inclusion `𝒜^2(G) ⊂ 𝒞(G)` of square-integrable
automorphic forms in the Schwartz space, as a consequence of
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
I.4.1 and I.4.11. From the inclusion, with (2.10) and Proposition 3.5,
Delorme obtains the absolute convergence of the pairing (3.7). For forms
in `𝒜^2_P` that pairing is an integral over
`M(𝔸)¹ × K`, and the estimate needed is one for the normalized Levi
slices `m ↦ δ_P(m)^{-1/2} φ(m k)` of Mœglin–Waldspurger I.2.17,
pp. 37–38. On the norm-one Levi the modulus `δ_P` is one, so these are
the values `φ(ι(x) k)` bounded here. The theorem is this Siegel-set
estimate for the Levi, uniform in `k ∈ K`. It is a pointwise bound and
does not itself state the inclusion of §3.4.

In the source, I.4.11 (pp. 74–77) says that an automorphic form with
unitary central character is square integrable exactly when the real
part of each of its cuspidal exponents along every standard parabolic
`P = MU` is a combination of the roots in `Δ_M` with strictly negative
coefficients. I.4.1 (p. 49) bounds an automorphic form on a Siegel
set by its cuspidal data, and the sufficiency part of I.4.11 applies
that bound with an auxiliary parameter to obtain square integrability.

The Lean proof is a derived argument that follows this pattern for the
ordinary constant terms along the relative maximal parabolics
`P_{J ∖ α}`, `α ∈ J`. It does
not pass through cuspidal exponents along all standard parabolics, and
it does not formalize I.4.1 or I.4.11 as stated.

- The strictness step corresponds to the necessity part of I.4.11,
  pp. 75–77. There the constant term along a maximal parabolic is square
  integrable on the part of a Siegel set, taken modulo `A_G`, where the
  corresponding simple root dominates, and this is tested by Fubini
  along the ray. Here
  the compact square-mass bound and its escaping-height tail give a
  pointwise limit along a discrete ray. The finite exponent expansion of
  the normalized constant term then forces strictly subunitary
  characters, and the weak constant term vanishes.
- The decay step uses the exponential damping in one root coordinate
  that underlies I.4.1 and the sufficiency part of I.4.11. Its
  conclusion is the pointwise logarithmic decay relative to the square
  root of the Siegel modulus stated above, not square integrability.
  The remainder after the ordinary constant term is bounded separately,
  from the growth of the first orbit derivatives.
