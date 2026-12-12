# Approximation by compactly supported Schwartz functions

`Langlands.RealReductive.SchwartzCompactApproximationStatement` states
that for a real reductive group with connected real points, Iwasawa
coordinates `d` and `f ∈ 𝒞(⁰G)` there is a sequence `g n ∈ 𝒞(⁰G)` of
compact support such that for every pair of words of left and right
invariant derivatives and every real `s`, the corresponding weighted
supremum of `f - g n` tends to zero. The supremum is taken in `ℝ≥0∞`.
The weight is `(1 + σ)^s / Ξ` as in `Schwartz`. Negative exponents
are allowed to facilitate use with `InvariantIntegralRegularityStatement`.
Their bounds follow from the exponent zero since `σ ≥ 0`.

Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Theorem 2, printed p. 20, gives density for the group with finite component
quotient there. Section 13, printed pp. 26–27, uses a smoothed cutoff and
estimates the error outside a growing ball by a higher seminorm. The
formulation here adapts this argument to the Library's `⁰G`, its Cartan
length and mixed derivatives. It applies also with compact central
directions and makes no restriction to finitely many compact types.

One way to obtain this version is to smooth the indicators of an exhaustion
by compact sets on **both** sides by fixed smooth compactly supported
kernels of integral one. Mixed derivatives then fall on those kernels,
with bounds independent of the compact set by translation invariance.
The cutoffs are eventually one near each fixed compact set. Multiply `f`
by them and use the product rule. Each term in the error vanishes on an
expanding length ball and is bounded in the weighted supremum by a constant
times a seminorm with one extra power of `1 + σ` divided by one plus the
radius. Integer radii suffice simultaneously for all the seminorms.
This module states the approximation, without proving it.

Source `harish-chandra-1966-discrete-series-ii`, SHA-256
`3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`,
Theorem 2, printed p. 20 and §13, printed pp. 26–27.
