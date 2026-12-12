# From compact tests to the compact Cartan invariant integral

`CompactCartanTestReductionStatement` states that the three assertions below,
together with `RegularOrbitalWeightIntegrableStatement R` for every real
reductive group in the same universes, imply all three conclusions of
`CompactCartanInvariantIntegralStatement`. The four new propositions are
statements only. They isolate the density argument in the compact Cartan
case of Harish-Chandra's regularity theorem.

## Approximation

`SchwartzSubmoduleCompactApproximationStatement` concerns a real reductive group
`R` with `IsConnectedRealPoints` and any Iwasawa coordinates `d`. Each
member of `schwartzSubmodule d` on `⁰G` is a limit of a sequence of compactly
supported members. For every pair of words of invariant derivatives and
every nonnegative real exponent, the corresponding real seminorm of the
difference tends to zero.

The model is Wallach, *Real Reductive Groups I* (1988), 7.1.1, Theorem (1),
printed p. 227. Wallach gives density in a Fréchet space, hence sequential
approximation. The specialization here uses the spherical function `Ξ`
and the weight `1 + σ` with `σ = cartanLength`. The two invariant actions
are specified by real words, which span the complex enveloping algebra.

## Two assertions for compact tests

Keep these hypotheses. Take an elliptic Cartan subalgebra `𝔥` with Cartan
subgroup `T` in `⁰G`, a positive system `P`, Haar measures on `⁰G` and `T`
(the latter also right invariant) and a compatible quotient measure on
`T\⁰G`. Write `F` for the invariant integral of a compactly supported
member `f` of the Schwartz space, on the ρ-cover of `T`.

* `CompactCartanTestEstimateStatement` bounds the norm of each word
  derivative of `F` at every regular point by a constant times a finite sum
  of the real Schwartz seminorms of `f`. The constant and seminorms are
  independent of the test and the point. This is the unweighted estimate
  suggested by continuity into `B(T')` in Wallach, 7.4.5–6, printed
  pp. 246–247. Wallach uses integral ρ. Here the second coordinate supplies
  the half-sum factor, and changing sheets negates the invariant integral.
  The quotient convention absorbs the mass of the compact subgroup into
  the constant when comparing with integration over the group.
* `CompactCartanTestExtensionStatement` asks for a function on the cover
  agreeing with `F` on the regular set and smooth wherever no noncompact
  imaginary positive root character equals one. This follows the form of
  Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs* (1994),
  §3.2, condition I2 on printed p. 579 and the assertion for orbital
  integrals on printed p. 580. All roots here are imaginary. The phase
  factors replace the absolute values in the square root of the absolute
  discriminant by the corresponding root factors. The extra half-sum
  factor on the cover is smooth. The statement includes the passage to
  these group, measure and cover conventions.

## Reason for the implication

Apply the estimates to differences of approximating tests. Smoothness of
the extensions and density of regular points propagate the uniform Cauchy
bounds for each derivative to the larger open set. In lifted exponential
coordinates, uniform convergence of derivatives of every order yields a
smooth limit. At a regular point the integrable orbital weight controls the
error by an order-zero Schwartz seminorm after passing from the centralizer
quotient to the Cartan quotient. This identifies the limit with the desired
integral there. Taking limits gives the same derivative estimates, which
are local in the choice of representative on the regular open set.
Compactness of `T` bounds every fixed weight `(1 + σ)^r` on it.
