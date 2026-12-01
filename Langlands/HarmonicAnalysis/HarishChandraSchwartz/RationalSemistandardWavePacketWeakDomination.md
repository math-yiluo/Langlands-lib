# Domination of the common-Levi weak terms by a Levi weight

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakDomination`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

In the proof of Proposition VI.4.1(ii), Waldspurger shows that the double integrals (7) are
absolutely convergent (printed p. 310). He uses two estimates:

1. By Corollary III.1.2 (printed p. 263) there is `c > 0` such that
   `|μ(ω)[e(s, ω, u')](m m_{P̄'}(u'))| ≤ c Ξ^{M}(m m_{P̄'}(u'))` for every `u' ∈ U'`, every
   `ω ∈ O` and every `s ∈ W(G|M)`. Here `e(s, ω, u')` are the summands of the weak constant
   term in the expansion (6), which comes from Proposition V.1.1 and Corollary V.2.3.
2. The integral of `δ_{P̄'}(m_{P̄'}(u'))^{1/2+ε} Ξ^{M}(m m_{P̄'}(u'))` over `U'` converges by
   Lemmas II.3.4 (printed p. 256) and II.4.3 (printed p. 261).

This module defines the Levi component `m_{P̄'}(g)` of the chosen Iwasawa factorization along
`P̄'` as a point of the literal Levi `M'`. It states the two estimates as one proposition
about an unspecified nonnegative weight `Φ` on `M'`, `CommonLeviWeakTermDominationStatement`,
and does not prove it. The module `RationalSemistandardWavePacketWeakRegularizationReduction`
proves `CommonLeviRegularizedWeakIntegrabilityStatement` from this proposition and
`OppositeWeakConstantTermIntegrabilityStatement`
(`commonLeviRegularizedWeakIntegrability_of_domination`).

## Notation

Let `q` be a semistandard index with presenting cocharacter `χ` (a `CocharacterPresentation`
`r`). Then `P' = P(χ)` has literal Levi `M' = levi q = Z(χ)(F)` and radical
`U' = radical q = U(χ)(F)`. The opposite parabolic is `P̄' = P(χ⁻¹)`
(`Dynamic.inverseCocharacter`), with Levi `Z(χ⁻¹)(F)` and radical `Ū' = U(χ⁻¹)(F)`.
`OppositeIwasawaFactorization r K` and `oppositeIwasawaModulus r K hFactor g = δ_{P̄'}(m_{P̄'}(g))`
come from `RationalSemistandardWavePacketWeakRegularization`. The weak constant term along
`P̄'` is `oppositeWeakConstantTerm` from `RationalSemistandardWavePacketWeakIntegral`. The
orbit coefficient `E^G_P Y_ω` is `C.componentCoefficient t Y ω`, and the packet density
`μ(ω)` is `GlobalForm.componentDensity`.

## The Levi component of the opposite Iwasawa factorization

- `oppositeDynamicLevi_le_levi r`: the Levi `Z(χ⁻¹)(F)` of `P(χ⁻¹)` is contained in `levi q`.
  The proof rewrites it with `Dynamic.centralizer_inverseCocharacter` (the centralizers of
  `χ` and `χ⁻¹` agree) and `CocharacterPresentation.levi_eq`. Together with
  `levi_le_oppositeDynamicLevi`, from `RationalSemistandardWavePacketWeakIntegral`, the
  two subgroups are equal.
- `oppositeIwasawaLevi r K hFactor g` is `m_{P̄'}(g)` as a point of `levi q`. It takes the
  factorization `g = p k` (`p ∈ P̄'(F)`, `k ∈ K`) chosen from `hFactor` and writes
  `p = m ū` with `m ∈ Z(χ⁻¹)(F)` and `ū ∈ Ū'`, as `sourceIwasawaCoordinates` does for the
  semidirect decomposition `dynamic_isSemidirectDecomposition`. The result is `m`, mapped
  into `levi q` by the previous inclusion. This is the same Levi coordinate whose modulus is
  `oppositeIwasawaModulus r K hFactor g`. Waldspurger writes `g = u_P(g) m_P(g) k_P(g)`, with the
  radical on the left (I.1, printed p. 240); the Levi component is the same for either order,
  because `m ū = (m ū m⁻¹) m` and `Ū'` is normal in `P̄'`.

## The statement

`CommonLeviWeakTermDominationStatement C hindex Q hK hPK ρ hi` carries the hypotheses of
`CommonLeviConstantTermStatement` in the order used by
`CommonLeviRegularizedWeakIntegrabilityStatement`: a generic cocharacter, a closed matrix
representation, a special-vertex compact `K`, the source compact and Haar compatibilities,
and Schwartz membership of the packets. For every unit `τ` with `τⁿ → 0`, every component
`t`, every index `q` with `q.levi = t.1.levi` (the common Levi `M' = M`), and every opposite
Iwasawa factorization `hFactor` along `P̄'` and `K`, it asserts that there is a function
`Φ : levi q → ℝ` with:

- `Φ x ≥ 0` for every `x`;
- for every section `Y` there is a constant `c` with
  `‖μ(ω) · oppositeWeakConstantTerm r τ (E^G_P Y_ω) x‖ ≤ c Φ(x)` for every orbit point `ω`
  and every `x ∈ M'`;
- for every `m ∈ M'` and every `ε > 0`, the function
  `u ↦ δ_{P̄'}(m_{P̄'}(u))^{1/2+ε} Φ(m m_{P̄'}(u))` on `U'`, with
  `δ_{P̄'}(m_{P̄'}(u)) = oppositeIwasawaModulus r K hFactor u` and
  `m_{P̄'}(u) = oppositeIwasawaLevi r K hFactor u`, is integrable for the Haar measure
  `subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)`.

### Relation to the source

Waldspurger takes `Φ = Ξ^{M}`, the Harish-Chandra function of the Levi (II.1). Defining
`Ξ^{M'}` needs a minimal parabolic subgroup of `M'` and the decomposition of `M'` with respect
to `K ∩ M'` (I.1, printed p. 240). The hypotheses of the statement do not supply these as
data, so the statement does not fix `Φ` and asks for some nonnegative weight.

The first clause is Waldspurger's first estimate in this form. He bounds each summand
`μ(ω) e(s, ω, u')` of the expansion (6) at the points `m m_{P̄'}(u')`. The section there is
the translate of `ψ` by `(k_{P̄'}(u'), 1)` with `k_{P̄'}(u') ∈ K`. Corollary III.1.2 bounds
the coefficients of a square-integrable representation of `M` by a multiple of `Ξ^{M}` on
all of `M`. Summing over the finite group `W(G|M)` with (6) bounds the weak term itself.
The statement asks for this bound for every section `Y`, at every point `x ∈ M'`, with a
constant depending on `Y`.

The second clause is the convergence of the inner integrals in (7). For `ε > 0`,
Lemma II.3.4 gives `C₀ - log δ_{P̄'}(m_{P̄'}(u)) ≥ C₁(1 + σ(u))`. So
`δ_{P̄'}(m_{P̄'}(u))^{ε}` decays faster than every power of `(1 + σ(u))⁻¹`. Lemma II.4.3
gives an integer `d` for which `δ_{P̄'}(m_{P̄'}(u))^{1/2} Ξ^{M}(m_{P̄'}(u)) (1 + σ(u))^{-d}` is
integrable on `U'`. This is applied with the roles of `P` and `P̄` exchanged: `U'` is the
radical opposite to `P̄'`, and the Remark after Proposition II.4.5 (printed p. 263) extends
II.4.3 to semistandard parabolics. For a fixed `m`, passing from `Ξ^{M}(m_{P̄'}(u))` to
`Ξ^{M}(m m_{P̄'}(u))` uses that `Ξ^{M}(m x) / Ξ^{M}(x)` is bounded in `x`. The clause is stated only for `ε > 0`. At `ε = 0` the
factor `(1 + σ(u))^{-d}` of Lemma II.4.3 is missing, and Waldspurger proves convergence
at `ε = 0` differently, with the polynomial decay of VI.3(5).
