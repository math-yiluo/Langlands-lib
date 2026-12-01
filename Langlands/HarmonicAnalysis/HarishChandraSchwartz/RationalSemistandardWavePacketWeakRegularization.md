# The regularized weak-term integral in the common-Levi constant term

The module `RationalSemistandardWavePacketWeakIntegral` defines the integrand
`e'(u) = ∫_O μ(ω) (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m) dω` of Waldspurger's integral `X^w`
over the radical `U'`, and states `CommonLeviWeakIntegralIdentityStatement`: if `e'`
is integrable on `U'`, the integral `∫_{U'} e'(u) du` equals `γ(G|M) c(G|M)²` times
the orbit integral of the Weyl sum of normalized comparisons at the pair of
identities. Waldspurger evaluates `X^w` in the proof of Proposition VI.4.1(ii)
(printed pp. 310–313) as follows:

1. regularize, `X^w(ε) = ∫_{U'} δ_{P̄'}(m_{P̄'}(u'))^{1/2+ε} e(u') du'` for `ε ≥ 0`;
   by Lemma II.3.4 this integral converges absolutely, uniformly in `ε`, so `X^w(ε)`
   is continuous at `ε = 0` and `X^w = lim_{ε→0⁺} X^w(ε)` (p. 310);
2. expand the weak constant term over `W(G|M)` with Proposition V.1.1 and Corollary
   V.2.3 (step (6), p. 310);
3. write `X^w(ε)` as the sum over `s ∈ W(G|M)` of the double integrals `X^w_s(ε)`
   over the orbit `O` and over `U'` (step (7), p. 310);
4. show that the inner integrals `Y_s(ω, ε)` over `U'` are bounded for small `ε` and
   converge at almost every `ω` (assertion (8), p. 311), and compute their limit
   ((9) and (10), pp. 311–313).

This file defines the objects of steps 1 and 3 and states the two analytic facts the
argument needs as propositions. It proves neither proposition. It proves that the
regularizing factor is positive, that the Iwasawa factorization it is built from
exists under the compact data of the source, and two identities that relate the new
integrand to `commonLeviWeakIntegrand`.

## The regularizing factor

Let `χ` be the presenting cocharacter `C.presentation q` of the index `q`, so that
`P' = P(χ)` has Levi `M' = levi q` and radical `U' = radical q`, and the opposite
parabolic is `P̄' = P(χ⁻¹)` with radical `Ū'`.

- `OppositeIwasawaFactorization r K` is the proposition that every `g` in `G(F)` is a
  product `p k` with `p` in the rational points of `Dynamic.parabolic` of
  `Dynamic.inverseCocharacter r.hom`, that is `P̄'(F)`, and `k` in `K`. This is the
  decomposition `G = P̄' K` of Waldspurger I.1 (p. 240), which defines `m_{P̄'}(g)`.
- `oppositeIwasawaModulus r K hFactor g` is `δ_{P̄'}(m_{P̄'}(g))`. It is
  `RationalDynamicSource.iwasawaModulus` for the inverse cocharacter: the Haar modulus
  character of conjugation `u ↦ x u x⁻¹` on the radical `Ū'`
  (`HaarModulus.closedRestrictCharacter`), evaluated on the Levi coordinate of the
  parabolic factor of `g` in the factorization `g = p k` chosen from `hFactor`. The
  definition takes any open subgroup `K`. When `K` is compact, as Waldspurger's
  maximal compact subgroup of I.1 is and as `K` is in the two statements below (which
  carry `hK : IsCompact K`), the value does not depend on the factorization: the
  modulus pulled back to `P̄'` is trivial on the compact group `P̄' ∩ K`
  (`sourceIwasawaCharacter_compact`), and `sourceIwasawaModulus_eq_weight_sq` writes
  it as the square of the Iwasawa weight `iwasawaWeight`. For a noncompact `K` the
  value may depend on the choice: for `G = GL₂(F)`, `K = G`, `χ(t) = diag(t, 1)`
  (so that `P̄'` is lower triangular), a uniformizer `ϖ` and `g = 1`, the
  factorizations `1 = 1 · 1` and `1 = diag(ϖ, 1) · diag(ϖ, 1)⁻¹` give the moduli `1`
  and `|ϖ|⁻¹`, because conjugation by `diag(ϖ, 1)` multiplies the lower unipotent
  coordinate by `ϖ⁻¹`. Restricted to `u` in `U'`,
  the radical opposite to `P̄'`, the function `u ↦ δ_{P̄'}(m_{P̄'}(u))` is the
  integrand of Waldspurger's constant `γ(P̄') = γ(G|M)` (I.1, the formula
  `γ(P) = ∫_{Ū} δ_P(m_P(ū)) dū` after (2), p. 240);
  `RationalDynamicSource.gamma_eq_lintegral_of_levi_rightInvariant` is this formula
  for the source constant of a dynamic parabolic.

Three facts about it are proved.

- `oppositeIwasawaModulus_pos`: the modulus is positive, because it is the real value
  of a unit of `ℝ≥0` (`sourceIwasawaModulus_pos`).
- `groupHom_neg_cocharacter_comp`: the negated cocharacter `-χ` of the split torus,
  composed with the torus embedding `i`, is `Dynamic.inverseCocharacter r.hom`. The
  proof rewrites the inverse cocharacter as composition with the power map `x ↦ x⁻¹`
  of `G_m` and uses `(-1) • χ = -χ`.
- `oppositeIwasawaFactorization_of_compactData`: compact data `dbar` for the index
  `SemistandardSpectralIndex.ofCocharacter hG (-χ)` with `dbar.compact = K` give
  `OppositeIwasawaFactorization r K`. The factorization field of `dbar` writes `g`
  as a point of the parabolic of `-χ` times a point of `K`, and by the previous fact
  that parabolic is `P̄'`. `SourceCompactCompatibility` contains
  `∀ p, (d p).compact = K`, so under it this applies to `d` at that index.

## The regularized integrand and its inner integral

Fix a unit `τ`, a component `t`, an index `q`, a section `v` and a point `m` of
`levi q`.

- `commonLeviWeakTerm C τ t q v m ω u` is the weak term
  `W(u, ω) = (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m)`:
  `oppositeWeakConstantTerm (C.presentation q) τ` applied to the right translate
  `g ↦ C.componentCoefficient t v ω (g u)`. The theorem
  `commonLeviWeakIntegrand_eq_integral_weakTerm` records, by `rfl`, that the
  integrand `commonLeviWeakIntegrand` of `RationalSemistandardWavePacketWeakIntegral`
  is its orbit integral against the packet density, `e'(u) = ∫_O μ(ω) W(u, ω) dω`.
- `commonLeviRegularizedWeakIntegrand C Q τ t q hFactor ε v m (u, ω)` is
  `δ_{P̄'}(m_{P̄'}(u))^ε μ(ω) W(u, ω)` on `U' × O`, with the real power `ε` of the
  positive modulus, the density `GlobalForm.componentDensity` of the packet data `Q`
  and the weak term above. The theorem `commonLeviRegularizedWeakIntegrand_zero`
  proves that at `ε = 0` it is `μ(ω) W(u, ω)`, the function whose orbit integral is
  `e'(u)`.
- `commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω` is the inner integral
  `Y(ω, ε) = ∫_{U'} δ_{P̄'}(m_{P̄'}(u))^ε μ(ω) W(u, ω) du` for the Haar measure
  `subgroupCompactOpenHaar K hK (radical q) _` on `U'`.

The published `RationalSemistandardWavePacketWeakIntegral.md` explains why
`W(u, ω) = δ_{P̄'}(m_{P̄'}(u))^{1/2} [(E^G_P ψ_ω)^{w,Ind}_{P̄'}(k_{P̄'}(u), 1)](m m_{P̄'}(u))`,
so that `e'(u) = δ_{P̄'}(m_{P̄'}(u))^{1/2} e(u)` with Waldspurger's `e`. Hence the
orbit integral of the regularized integrand at `u` is
`δ_{P̄'}(m_{P̄'}(u))^{1/2+ε} e(u)`, and its integral over `U' × O` is Waldspurger's
`X^w(ε)` (p. 310). The factor is `δ^ε`, not `δ^{1/2+ε}`, because the weak term
already contains `δ^{1/2}`. By step (6), `Y(ω, ε) = Σ_{s ∈ W(G|M)} Y_s(ω, ε)`, where
`Y_s(ω, ε)` is the inner integral of Waldspurger's (7).

## The two statements

Both statements assume the hypotheses of `CommonLeviWeakIntegralStatement`, which are
those of `CommonLeviConstantTermStatement`: `IsGenericCocharacter i ν`,
`IsClosedSubgroup ρ`, `WeakExpansion.IsSpecialVertexCompact ν hi K`,
`SourceCompactCompatibility`, `∀ p, SourceLeviQuotientHaar a mu p` and
`ComponentSchwartzMembershipStatement`. Both quantify over every unit `τ` with
`τⁿ → 0`, every component `t`, every index `q` with `q.levi = t.1.levi`, every proof
`hFactor` of `OppositeIwasawaFactorization (C.presentation q) K`, every section `v`
and every `m` in `levi q`. The orbit measure is
`GlobalSynthesis.componentOrbitMeasure a ha mu hindex t`. No further analytic
hypothesis is assumed.

- `CommonLeviRegularizedWeakIntegrabilityStatement`: for every real `ε > 0` the
  regularized integrand is integrable on `U' × O` for the product of the Haar measure
  on `U'` and the orbit measure. In Waldspurger's proof (p. 310) this is the absolute
  convergence of the double integrals (7), summed over `s ∈ W(G|M)` with (6). It
  rests on Corollary III.1.2, which bounds `|μ(ω)[e(s, ω, u')](m m_{P̄'}(u'))|` by
  `c Ξ^M(m m_{P̄'}(u'))` uniformly in `u'`, `ω` and `s`, and on Lemmas II.3.4 and
  II.4.3.
- `CommonLeviRegularizedWeakLimitStatement`: assume in addition
  `LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t)` and a
  system `lift` of compact Weyl lifts with `liftClass (lift w) = w` for every class
  `w`, as in `CommonLeviWeakIntegralIdentityStatement`. Then there are `ε₀ > 0` and
  `B` such that, for every `ε` in `]0, ε₀[`, `‖Y(ω, ε)‖ ≤ B` at almost every `ω`, and
  at almost every `ω`, `Y(ω, ε)` tends, as `ε → 0⁺`, to
  `sourceWeylScale hG C.presentation hK t.1` times the Weyl conjugacy sum
  `semistandardWeylConjugacySum` of `constantTermWeylOrbit C (lift w) v ω 1 m`. In
  Waldspurger's notation the limit is
  `γ(G|M) c(G|M)² Σ_{s ∈ W(G|M)} E^M_M[(°c_{P'|P}(s, ω)ψ_ω)(1, 1)](m)`. This is
  assertion (8) (p. 311), summed over `s` with (6), and its proof: the reduction to
  the integrals `Y_s(v, v̌, χ, ε)` (p. 311), their expression (9) through the
  intertwining operator `J_{P'|P̄'}` with Proposition IV.2.1 and the boundedness near
  `ε = 0` (p. 312 to the top of p. 313), and the limit (10) computed with IV.3 (4)
  and `μ(ω) = γ(G|M)² c(G|M)² j(ω)⁻¹` (p. 313). Waldspurger bounds `Y_s` on all of
  `O × ]0, ε₀[`; the statement asks for the bound only at almost every `ω` for each
  `ε`, which is what dominated convergence on `O` uses. In the definition of
  `Y_s(v, v̌, χ, ε)` on p. 311 the exponent is printed `1/2 + 2ε`; the rest of the
  argument, from the induced space `I^G_{P̄'}[s(ω ⊗ χ) ⊗ δ^ε_{P̄'}]` on p. 312 on,
  uses the exponent `1/2 + ε` of (7), which is the one used here.

The limit is the integrand of the right side of
`CommonLeviWeakIntegralIdentityStatement`. The two statements give that identity by
Waldspurger's argument on p. 311. If `e'` is integrable, dominated convergence on `U'`
gives `∫_{U'} e' = lim_{ε→0⁺} ∫_{U'} δ_{P̄'}(m_{P̄'}(u))^ε e'(u) du`; the integrability
of the regularized integrand at `ε = 1` dominates the factor `δ^ε ≤ 1 + δ`. Fubini's
theorem writes the regularized integral over `U'` as `∫_O Y(ω, ε) dω`, and dominated
convergence on `O`, which has finite measure, gives the limit. This file does not
contain that deduction.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
source ID `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`; PDF page =
printed page − 234. The proof of Proposition VI.4.1(ii), printed pp. 310–313
(PDF pp. 76–79): the regularization `X^w(ε)`, (6) and (7) on p. 310, assertion (8)
on p. 311, its proof with (9) and (10) on pp. 311–313. The decomposition `G = P K`
and the constant `γ(P) = γ(G|M)` are in I.1, pp. 240–241 (PDF pp. 6–7).
Proposition V.1.1 is on p. 289 and Corollary V.2.3 on p. 294.
