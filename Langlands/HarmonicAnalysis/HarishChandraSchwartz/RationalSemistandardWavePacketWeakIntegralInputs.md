# Analytic inputs of the common-Levi weak-term integral

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralInputs`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

Waldspurger's proof of Proposition VI.4.1(ii) (printed pp. 306–310) writes the constant
term `f^{(P')}(m)` of a one-orbit wave packet `f = ∫_O μ(ω) E^G_P ψ_ω dω` along a parabolic
`P'` with the same Levi `M' = M` as an integral `X^w` of weak constant terms along the
opposite parabolic `P̄'`. That identity is `CommonLeviWeakIntegralStatement` in
`RationalSemistandardWavePacketWeakIntegral`. Its proof uses four analytic facts about the
orbit coefficients `E^G_P ψ_ω`. This module defines two auxiliary objects and states those
four facts as propositions. It proves none of the four.

The module `RationalSemistandardWavePacketWeakIntegralReduction` proves
`CommonLeviWeakIntegralStatement` from the four propositions
(`commonLeviWeakIntegralStatement_of_inputs`).

## Notation

Let `q` be a semistandard index with presenting cocharacter `χ` (a
`CocharacterPresentation`), so that `P' = P(χ)`, the literal Levi is `M' = levi q = Z(χ)(F)`
and the radical is `U' = radical q = U(χ)(F)`. The opposite parabolic is `P̄' = P(χ⁻¹)`,
with radical `Ū' = U(χ⁻¹)(F)` (`Dynamic.inverseCocharacter`). Let `τ` be a unit of `F` with
`τⁿ → 0`. Waldspurger's element `a ∈ A_{M'}` with `|α(a)|_F < 1` for every root `α` of `P'`
corresponds to `a = χ(τ)`. Its inverse is `χ⁻¹(τ)`, the point
`Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter χ) τ` of the Levi of `P(χ⁻¹)`; the
module `RationalSemistandardWavePacketWeakIntegralReduction` proves this
(`dynamicCocharPoint_inverseCocharacter_eq`).

For a component `t`, a section `Y` and an orbit point `ω`, the orbit coefficient
`E^G_P Y_ω` is `C.componentCoefficient t Y ω`. The packet density `μ(ω)` is
`GlobalForm.componentDensity` and the orbit measure is
`GlobalSynthesis.componentOrbitMeasure`. The action of `G × G` on sections is the smooth
action `SourceForm.smoothAction` (Waldspurger's `ρ₁ × ρ₂`), and its first factor alone is
`componentFirstAction`.

## Definitions

- `cocharPoint_mem_levi`: the point `χ(τ)` lies in the literal Levi `levi q`. It lies in
  the centralizer of `χ`, which is the Levi by `CocharacterPresentation.levi_eq`.
- `presentationPoint r τ`: the point `a = χ(τ)` as an element of `levi q`.
- `oppositePositiveConstantTerm r τ φ x`: the constant term of `φ` along `P̄'`, read along
  the powers of `χ⁻¹(τ)` (`Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter χ) τ φ`),
  minus its weak part along right translation by those powers (`positivePart`, the
  complement of `weakPart`), evaluated at `x` in the Levi of `P(χ⁻¹)`. Together with
  `oppositeWeakConstantTerm` from `RationalSemistandardWavePacketWeakIntegral`, it gives
  Waldspurger's decomposition `φ_{P̄'} = φ^w_{P̄'} + φ^+_{P̄'}` of step (3) on p. 307 (the
  positive term is defined on p. 299). This identification needs `τⁿ → 0`, which is
  assumed throughout. For `τ = 1` the translations are trivial, every function lies in the
  weak part, and the positive part defined here is zero, while Waldspurger's positive term
  of a tempered coefficient can be nonzero. The
  two are evaluated at different types of points: `oppositeWeakConstantTerm` at points of
  `levi q`, `oppositePositiveConstantTerm` at points of the Levi of `P(χ⁻¹)`, which
  contains `levi q` (`levi_le_oppositeDynamicLevi`).

## The four statements

Each statement carries the hypotheses of `CommonLeviConstantTermStatement` up to Schwartz
membership, in the same order as `CommonLeviWeakIntegralStatement`: a generic cocharacter
(`IsGenericCocharacter`), a closed matrix representation (`IsClosedSubgroup`), a
special-vertex compact `K` (`WeakExpansion.IsSpecialVertexCompact`), the source compact
and Haar compatibilities (`SourceCompactCompatibility`, `SourceLeviQuotientHaar`) and
Schwartz membership of the packets (`ComponentSchwartzMembershipStatement`). Each then
takes a unit `τ` with `τⁿ → 0`, a component `t` and an index `q` with its presenting
cocharacter `χ = C.presentation q`. Write `c = χ⁻¹(τ)`, `a = χ(τ)` and
`D = Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter χ)`, the square root of the
modulus of the Levi of `P(χ⁻¹)` on `Ū'`.

1. `OppositeConstantTermThresholdStatement` (step (2), p. 307). For every compact open
   subgroup `H` of `G(F)` there is `N` such that, for every section `Y` fixed by `H` in
   both factors, every orbit point `ω` and every `n ≥ N`,
   `D(cⁿ)⁻¹ (E^G_P Y_ω)(cⁿ) = (E^G_P Y_ω)_{P̄'}(cⁿ)`. Since `cⁿ = a⁻ⁿ`, this is
   Waldspurger's `(E^G_P ψ_{n,ω})(a⁻ⁿ) = δ_{P̄'}(a)^{-n/2} (E^G_P ψ_{n,ω})_{P̄'}(a⁻ⁿ)`.
   Waldspurger applies it to the sections `ψ_n`, which are `H × H`-invariant, and takes
   `N` from I.5 and Proposition I.4.3, using that `C^∞(O,P)^{H×H}` is a finitely
   generated `C^∞(Im X(M))`-module (VI.1). The statement here asks for one threshold for
   all `H × H`-invariant sections and all `ω`, for every compact open `H`.
2. `OppositePositiveConstantTermDecayStatement` (the bound (4) on p. 308, proved on
   pp. 308–309 from Lemmas VI.2.2, VI.2.3 and II.1.1). Let `H` be a compact open subgroup with an Iwahori
   factorization `H = (H ∩ Ū')(H ∩ M')(H ∩ U')` contracted by `a`
   (`Jacquet.IsIwahoriContraction H U' M' Ū' a`), and let `w` be a section fixed by `H`
   in both factors, given as an element of the `H`-fixed vectors of the first factor.
   Let `T = Jacquet.compressedAction` be the action of `a` on these fixed vectors
   followed by the normalized average over `H`. Then there are `N`, `A` and `0 ≤ r < 1`
   such that `|(E^G_P (Tⁿw)_ω)^+_{P̄'}(cⁿ)| ≤ A δ_{P'}(a)^{n/2} rⁿ` for all `n ≥ N` and
   all `ω`, where `δ_{P'} = semistandardUnipotentModulus q`.
   Waldspurger's `ψ_n = ∫_{H∩U'} ρ₁(u'aⁿ)ρ₂(m'⁻¹)ψ du'` is `mes(H ∩ U')` times `Tⁿ w`
   for `w = ρ₂(m'⁻¹)ψ`. His bound is
   `C δ_{P'}(a)^{n/2} (1 + σ(aⁿ))^d e^{-ε|H_0(aⁿ)|}` for all `n` and `ω`. If `P'` is
   proper, some root `α` of `P'` satisfies `|α(a)|_F < 1`, so `⟨α, H_0(a)⟩ ≠ 0` and
   `H_0(a) ≠ 0`. Since `σ(aⁿ) ≤ n σ(a)` and `H_0(aⁿ) = n H_0(a)`, the bound is then at most
   a multiple of `δ_{P'}(a)^{n/2} rⁿ` for any `r` with `e^{-ε|H_0(a)|} < r < 1`. If
   `P' = G`, the positive part is zero, because the centre acts unitarily on the
   coefficients (Lemma VI.2.3, p. 299: "On suppose P' propre sinon
   (E^G_P ψ_ω)^+_{P'} = 0"), and any `r` works. The form with `rⁿ` is all that the proof of
   `X^+ = 0` uses.
3. `OppositeWeakConstantTermIntegrabilityStatement`. For every section `Y` and every
   `x ∈ levi q`, the function `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is integrable on the
   orbit. Waldspurger integrates these functions over `O` in the definition of `X^w`
   (p. 307) and in the change of variables (p. 309) without comment. By Lemma VI.2.1(ii)
   (p. 296, proof pp. 297–298), for a semi-standard parabolic `P'`, every `m' ∈ M'` and
   every smooth section `ψ`, the map `ω ↦ (E^G_P ψ_ω)^w_{P'}(m')` is `C^∞` on `O`. Its
   proof writes the weak constant term of a specialized generator as a regular rational
   function of the point of `Im X(M)`. The density `μ` is continuous and the orbit is
   compact, so it has finite measure. Together these give integrability.
4. `CommonLeviWeakIntegrabilityStatement` (p. 310, VI.3 (5) and Lemma II.4.3). For `q`
   with `q.levi = t.1.levi`, every section `v` and every `m ∈ levi q`, the weak integrand
   `commonLeviWeakIntegrand C hindex Q τ t q v m` (Waldspurger's
   `e'(u') = ∫_O μ(ω)(ρ(u') E^G_P v_ω)^w_{P̄'}(m) dω`) is integrable on `U'` for the
   Haar measure `subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)`. This is
   the first assertion of `CommonLeviWeakIntegralStatement`.

## How the four statements give the weak-term integral

With `H` fixing `w = ρ₂(m⁻¹)v` in both factors and contracted by `a`, the normalized
radical truncation `rationalSemistandardWavePacketRadicalLimit` (steps (1)–(2)) expresses
`f^{(P')}(m)` as the limit of `δ_{P'}(m)^{1/2} δ_{P'}(a)^{-n} mes(H ∩ U') f_{Tⁿw}(a⁻ⁿ)`,
where `f_{Tⁿw}` is the packet of `Tⁿw`. Statement 1 replaces the value at `a⁻ⁿ` by the
constant term along `P̄'` for `n ≥ N`. Statement 3 makes the orbit integrals of the weak
parts well defined and linear in the section. Statement 2 sends the positive parts to
`0`. The weak parts are computed by the change of variables of p. 309, and statement 4
lets the truncated weak integrals converge to `∫_{U'} e'(u') du'`.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082):
proof of Proposition VI.4.1, printed pp. 307–310: the threshold before (3) on p. 307, the
bound (4) on pp. 308–309, the change of variables on p. 309 and the convergence on p. 310.
The threshold uses I.5 and Proposition I.4.3, the bound uses Lemmas VI.2.2, VI.2.3 (p. 299)
and II.1.1, the orbit integrability uses Lemma VI.2.1(ii) (p. 296), and the convergence uses
VI.3 (5) and Lemma II.4.3.
