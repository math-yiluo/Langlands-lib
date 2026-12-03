# Holomorphy and continuation values of the regularized Levi integral

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic`, namespace
`Langlands.Global.ArthurTruncation`. It proves the four clauses listed in the proposition
`Langlands.Global.LeviRegularizedTruncatedInnerProductBasicStatement` as separate theorems with
explicit hypotheses, and does not state that proposition itself. The fourth clause,
sesquilinearity, is proved under the hypothesis that the integrals of all pairs converge on a
common open region (see below). It is the Levi analogue of
`Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic`, whose height lemmas and linearity
of the integrand it reuses.

For the Levi component `M_Q` of a standard parabolic subgroup `Q` (with `Δ_0^Q = SQ ⊆ Δ_0`),
`leviTwistedTruncatedInnerProduct` is the weighted adelic version of the `K`-average of
`I^{M_Q}(φ(· k), ψ(· k), T, ω)`. It is a finite sum over `R ⊆ Q` of iterated integrals over `K`
and `(R ∩ M_Q)(F) \ M_Q(𝔸)`, with weight `β` in the split-direction coordinates. Where they
converge absolutely, Fubini's theorem (`integral_prod`) turns these into integrals over the
product space of the form `∫ f(z) e^{ω(H(z))} dz`, with `H(k, m) = H_R(m) − H_Q(m) ∈ 𝔞_0`.
The abstract module `Langlands.Analysis.Meromorphic.TwistedIntegralContinuation` applies to
such sums.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`: §5.2, printed p.320 (PDF p.329), for
the regularization of the twisted integrals, and §7, printed p.324 (PDF p.333), for its use on the
norm-one Levi component `M_Q`. Lapid credits H. Jacquet, E. Lapid and J. Rogawski, *Periods
of automorphic forms*, J. Amer. Math. Soc. 12 (1999), §12, printed pp.207–208, where equation
(48) is evaluated using a Levi pairing averaged over `K`. The properties of the weighted
regularization follow by reduction to the abstract continuation module.

## Results

- `sFinite_leviParabolicQuotientMeasure` (instance): the quotient measure on
  `(R ∩ M_Q)(F) \ M_Q(𝔸)` of an s-finite measure is s-finite. It is a pushforward of a
  restriction. This is needed for Fubini's theorem.
- `levelProjection_height_leviParabolicRational_mul`: for `Δ_0^R ⊆ J ⊆ Δ_0`, the projection
  `H_J` of the height is left invariant under the rational points `(R ∩ M_Q)(F)` of `M_Q`, read
  in `G(𝔸)`. Such a point lies in `R(F)`, hence in the rational points of `P_J ⊇ R`
  (`parabolicRationalSubgroup_mono`), and `levelProjection_height_rational_mul` applies.
- `measurable_leviHeightDifference_out`: for every complex-valued real linear form `ℓ`, the
  function `q ↦ ℓ(H_R(q.out) − H_Q(q.out))` on `(R ∩ M_Q)(F) \ M_Q(𝔸)` is measurable. It is the
  descent of a continuous `(R ∩ M_Q)(F)`-invariant function on `M_Q(𝔸)`; continuity comes from
  `continuous_complexLinearMap_height` and the continuity of the maps `M_Q(𝔸) → Q(𝔸) → G(𝔸)`.
- `leviTwistedPairingIntegrand_eq_mul_cexp`: the integrand of the `R`-term is the integrand at
  `ω = 0` times `e^{ω(H_R − H_Q)}`.
- `isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct`, for `SQ ⊆ Δ_0` and `μ_M` s-finite`.
  The region of absolute convergence is convex in linear coordinates and the Levi integral is
  holomorphic on its interior. The region is defined by integrability on the product
  `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`. The lemma `isConvexHolomorphicOn_sum_integral_mul_cexp`
  applies to the product integrals,
  and these equal the iterated integrals by `integral_prod`. `IsConvexHolomorphicOn.congr`
  transfers holomorphy.
- `hasRegularizedLeviTruncatedInnerProduct_iff`: the continuation values
  `HasRegularizedLeviTruncatedInnerProduct` are by definition the continuation values
  `HasContinuationValue` of the abstract module.
- Clause 1, `regularizedLeviTruncatedInnerProduct_eq`: every continuation value at `ω₀` is the
  regularized value `regularizedLeviTruncatedInnerProduct` at `ω₀`.
- Clause 2, `isOpen_preimage_setOf_hasRegularizedLeviTruncatedInnerProduct` and
  `isHolomorphicInCoordinatesOn_regularizedLeviTruncatedInnerProduct`: the set of points with a
  value is open in linear coordinates, and the regularized value is holomorphic there.
- Clause 3, `hasRegularizedLeviTruncatedInnerProduct_of_convergent`: if the continuation has a
  value at some point, and the integrals converge absolutely on a set `W ∋ ω₀` open in linear
  coordinates, then the value of the integral at `ω₀` is a value of the continuation at `ω₀`.
- `leviTwistedPairingIntegrand_linearCombination`: for `Δ_0^R = SR ⊆ Δ_0`, the integrand of the
  `R`-term of `∑_a c_a φ_a`, `∑_b d_b ψ_b` is `∑_{a,b} c_a conj(d_b)` times the integrand of
  `φ_a`, `ψ_b`. The `φ_a` and `ψ_b` are continuous and left invariant under the rational points
  `N_{R'}(F)` of the unipotent radical of every standard parabolic `R' ⊆ R`. The proof is
  `relativeTruncation_linearCombination` for `Λ^{T,R}`, then expansion of the product (the
  private lemma `mul_sum_mul_conj_sum_expand`).
- Clause 4, `hasRegularizedLeviTruncatedInnerProduct_linearCombination`, for `SQ ⊆ Δ_0` and
  `μ_M` s-finite: let `φ_a`, `ψ_b` be finite families as above, invariant for every `R ⊆ Q`, such
  that every pair has the continuation value `v_{ab}` at `ω₀`. Suppose also that the integrals of
  all pairs converge absolutely on a common nonempty set `W` open in linear coordinates. Then
  `∑_a c_a φ_a`, `∑_b d_b ψ_b` have the continuation value `∑_{a,b} c_a conj(d_b) v_{ab}` at
  `ω₀`. Proof: on `W` the integrand of the combination is a finite sum of integrable functions on
  the product space. Each iterated integral is therefore a product integral (`integral_prod`),
  which splits by `integral_finsetSum` and `integral_const_mul` and is then turned back into
  iterated integrals. Then apply `hasContinuationValue_sum₂`.
- `hasRegularizedLeviTruncatedInnerProduct_linearCombination_of_isAutomorphicOn`: the same for
  automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` for the canonical standard parabolic family, using
  `isLeftInvariantUnder_unipotent_of_isAutomorphicOn`.

As for `I_P`, the common region `W` is needed. Each continuation value of a pair comes with its
own open set of convergence, and nothing in the other hypotheses of clause 4 makes these sets
meet. This module does not prove convergence of the Levi integrals.
