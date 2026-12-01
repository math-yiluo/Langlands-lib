# Inputs of the convergence of the common-Levi weak-term integral

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityInputs`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

In the proof of Proposition VI.4.1(ii) (printed p. 310), Waldspurger shows that the weak
integrand

`e'(u') = ∫_O μ(ω) (ρ(u') E^G_P ψ_ω)^w_{P̄'}(m) dω`

is integrable on the radical `U'` of a parabolic `P'` with the same Levi `M' = M` as `P`.
In the Library this is `CommonLeviWeakIntegrabilityStatement` (module
`RationalSemistandardWavePacketWeakIntegralInputs`), and the integrand is
`commonLeviWeakIntegrand`. Waldspurger's argument has two analytic inputs. This module
states each of them as a proposition and proves neither. The module
`RationalSemistandardWavePacketWeakIntegrabilityReduction` proves
`CommonLeviWeakIntegrabilityStatement` from the two propositions
(`commonLeviWeakIntegrabilityStatement_of_inputs`).

## Notation

As in `RationalSemistandardWavePacketWeakIntegralInputs`: `q` is a semistandard index with
presenting cocharacter `χ = C.presentation q`. So `P' = P(χ)`, the literal Levi is
`M' = levi q`, and its radical is `U' = radical q`. The opposite parabolic is
`P̄' = P(χ⁻¹)` (`Dynamic.inverseCocharacter`), with radical
`Ū' = BruhatTits.DynamicUnipotentContainment.unipotentPoints (Dynamic.inverseCocharacter χ)`.
For a unit `τ` with `τⁿ → 0`, `oppositeWeakConstantTerm (C.presentation q) τ φ x` is the
weak constant term `φ^w_{P̄'}(x)`. The orbit coefficient `E^G_P Y_ω` is
`C.componentCoefficient t Y ω`, the density `μ` is `GlobalForm.componentDensity`, and the
orbit measure is `GlobalSynthesis.componentOrbitMeasure`. The height is
`σ = rationalHeight ρ`. For a model `s : SemistandardLeviCompactTrace q K ν` of `M'` that
carries the trace of `K`, the Harish-Chandra function of `M'` is
`Ξ^{M'} = s.model.literalXi s.isCompact s.iwasawa`. The absolute value of
`Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter χ) z` is `δ_{P̄'}(z)^{1/2}`, the
square root of the modulus of `z ∈ M'` acting on `Ū'`.

Both statements carry these hypotheses: a generic cocharacter (`IsGenericCocharacter`), a
closed matrix representation (`IsClosedSubgroup`), and a special-vertex compact `K`
(`WeakExpansion.IsSpecialVertexCompact`). The first statement also carries the remaining
hypotheses of `CommonLeviConstantTermStatement`, in the same order as
`CommonLeviWeakIntegrabilityStatement`: the source compact and Haar compatibilities
(`SourceCompactCompatibility`, `SourceLeviQuotientHaar`) and Schwartz membership of the
packets (`ComponentSchwartzMembershipStatement`).

## Heights

Waldspurger's height (I.1, p. 242) is `σ₀(g) = log ‖τ(g)‖` for an algebraic embedding
`τ : G → GL_n` with `τ(K) ⊂ GL_n(O)`. Here `‖·‖` is the largest normalized absolute value
of an entry of `τ(g)` or `τ(g)⁻¹`, and `‖k₁ g k₂‖ = ‖g‖` for `k₁, k₂ ∈ K`. His estimates
(II.1.2, II.3.4, II.4.3, VI.3 (5)) are stated for such a `σ₀`. The Lean propositions use
`σ = rationalHeight ρ` for an arbitrary closed matrix representation `ρ`. It is given by
the same formula, but `ρ(K)` need not lie in `GL_N(O)`. Then `σ` need not be
`K`-invariant. For example, take `G = GL_3`, `K = GL_3(O)`, and conjugate the standard
embedding by `diag(ϖ⁻¹, 1, 1)`. The resulting height is positive at `I + E₁₂ ∈ K`, while
the height of the standard embedding vanishes on `K`.

The source estimates transfer to `σ` as follows. The compact group `ρ(K)` stabilizes an
`O`-lattice `L ⊂ F^N`. In a basis of `L`, the conjugate `ρ₀ = g ρ g⁻¹` is a closed matrix
representation with `ρ₀(K) ⊂ GL_N(O)`. So `σ₀ = rationalHeight ρ₀` is a height as in I.1.
For two closed matrix representations, `1 + σ` and `1 + σ₀` are each bounded by a multiple
of the other (`exists_one_add_rationalHeight_le`, applied in both directions). Hence each
polynomial weight `(1 + σ)^a` is bounded above and below by constant multiples of
`(1 + σ₀)^a`. Estimates with such weights therefore hold for `σ` with other constants.

## `CommonLeviWeakPacketDecayStatement`

Let `τ` be a unit with `τⁿ → 0`, let `t` be a component, and let `q` be an index with
`q.levi = t.1.levi`. Let `s` be a model of `M'` carrying the trace of `K`. For every
section `Y` and every real `r`, the statement gives a constant `c` such that, for every
`x ∈ M'`,

`|∫_O μ(ω) (E^G_P Y_ω)^w_{P̄'}(x) dω| ≤ c Ξ^{M'}(x) (1 + σ(x))^{-r}`.

**Origin.** This is the bound (5) of section VI.3 (printed p. 304). Waldspurger applies it
on p. 310 with the parabolic `P̄'`, whose Levi is `M' = M`. In VI.3, `f^w_{φ,ψ}` is
defined on p. 303 by replacing, in the packet integral (1), the coefficient
`(E^G_P sp_χ ψ)(g)` by its weak constant term `(E^G_P sp_χ ψ)^w_{P'}(m')`. That is the
orbit integral of weak constant terms on the left-hand side above. The bound (5) says that
for every `r'` there is a finite set `D_{r'}` of constant-coefficient differential
operators on the character torus `Im X(M)` of the inducing Levi `M` such that
`|f^w_{φ,ψ}(m')| ≤ ν^M(D_{r'}, φ) Ξ^{M'}(m') (1 + σ₀(m'))^{-r'}` for all `m' ∈ M'`. Here
`ν^M(D, φ) = sup{|dφ(χ)| : d ∈ D, χ ∈ Im X(M)}` is the seminorm of the function `φ` on
`Im X(M)` defined on p. 302, and `Ξ^{M'}` is the spherical function of `M'`. The bound
comes from writing `f^w_{φ,ψ}` as a finite sum of wave packets on `M'` (Proposition V.1.1,
Corollary V.2.3) and applying the
Schwartz property of wave packets of `M'`. Waldspurger states VI.3 for standard `P'`. The
semi-standard parabolic `P̄'` is conjugate to a standard one by a representative in `K` of
an element of the Weyl group, since `K` fixes a special vertex. The bound transfers along
this conjugation. If `M' = G`, then `P̄' = G`. The presenting
cocharacter is then central, the weak constant term of each coefficient is the coefficient
itself, and the bound is the Schwartz membership hypothesis.

**Differences in form.** The constant `c` absorbs the seminorm of the section. Statement
(5) is uniform in the test function, and the statement here fixes `Y`. The height `σ₀` of
(5) is replaced by `σ` as explained under Heights. The statement is asserted for every model
`s` of `M'` carrying the trace of `K`. Transport the compact of the model, a minimal
parabolic of the model and the spherical integral `∫ δ₀(m₀(k x))^{1/2} dk` that defines
`literalXi` along the model's point identification with `M'`. The compact goes to
`M' ∩ K` by the trace condition, which fixes this group for every model. The minimal
parabolic goes to a minimal parabolic of `M'`, and the integral becomes Waldspurger's
`Ξ^{M'}` for `M' ∩ K` (II.1, p. 252). This function does not depend on the minimal
parabolic: by I.1 (p. 240), `M' ∩ K` has, relative to `M'`, the properties of `K`
relative to `G`, so two minimal parabolics of `M'` are conjugate by an element of
`M' ∩ K`. Hence every model gives the same `Ξ^{M'}`.

The Library's `oppositeWeakConstantTerm` is the weak part with respect to the powers of the
single element `χ⁻¹(τ)`, whose centralizer is `M'`.
For a coefficient of a tempered representation this agrees with Waldspurger's weak constant
term (Lemma III.5.1, p. 269). By the proof of that lemma, the exponents of the non-weak part
have nonzero real parts in a closed cone that meets the hyperplane where `χ⁻¹(τ)` has
absolute value one only at `0`.

## `OppositeIwasawaLeviWeightIntegrabilityStatement`

This statement takes `hG` and `ν` explicitly. For every index `q`, every presentation `r`
of `q` with cocharacter `χ`, and every model `s` of `M'` carrying the trace of `K`, it gives
an exponent `e` with the following property. For every `m ∈ M'` there is a function `w`
on `U'`, integrable for `subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)`,
such that

`δ_{P̄'}(z)^{1/2} Ξ^{M'}(m z) (1 + σ(m z))^{-e} ≤ w(u)`

whenever `u ∈ U'` factors as `u = z n k` with `z ∈ M'`, `n ∈ Ū'` and `k ∈ K`.

**Origin.** On p. 310 Waldspurger bounds `|e(u')|` by
`c Ξ^M(m m_{P̄'}(u')) (1 + σ₀(m m_{P̄'}(u')))^{-r}` and concludes from Lemma II.4.3 that
`∫_{U'} δ_{P̄'}(m_{P̄'}(u'))^{1/2} |e(u')| du'` converges. Lemma II.4.3 (p. 261), for the
parabolic `P̄'` with opposite radical `U'`, gives a `d` such that
`∫_{U'} δ_{P̄'}(m_{P̄'}(u))^{1/2} Ξ^{M'}(m_{P̄'}(u)) (1 + σ₀(u))^{-d} du` converges. The
remark after Proposition II.4.5 (p. 263) allows semi-standard parabolics. Here `σ₀` is a
`K`-adapted height as under Heights, and `Ξ^{M'}` is the function of every model (see the
first statement). To pass to the weight of the statement, fix `m ∈ M'` and a factorization
`u = z n k`. The following facts are used:

- Left translate by `m`. Since `σ ≥ 0` and `σ(g h) ≤ σ(g) + σ(h)` (`rationalHeight_mul_le`),
  `1 + σ(z) ≤ (1 + σ(m⁻¹))(1 + σ(m z))`. Hence, for `e ≥ 0`,
  `(1 + σ(m z))^{-e} ≤ (1 + σ(m⁻¹))^{e} (1 + σ(z))^{-e}`. The loss depends on `m` only
  through the constant.
- Lemma II.1.2 (p. 251), applied in `M'`: there is `d'`, independent of `m`, and a constant
  `C_m` with `Ξ^{M'}(m z) ≤ C_m Ξ^{M'}(z) (1 + σ₀(z))^{d'}` for all `z ∈ M'`.
- The heights: `(1 + σ(z))^{-e} ≤ A^e (1 + σ₀(z))^{-e}` for a constant `A`, as under Heights.
- Lemma II.3.4 (p. 256), for `P̄'`: `1 + σ₀(u) ≤ C (1 + σ₀(m_{P̄'}(u)))` on `U'`. The Levi
  factor `m_{P̄'}(u)` is `z`: from `u = z n k` we get `u = (z n z⁻¹) z k`, and `Ū'` is normal
  in `P̄'`.
- The factor `z` is determined by `u` up to right multiplication by `M' ∩ K`, because
  `P̄' ∩ K = (M' ∩ K)(Ū' ∩ K)` for the compact of a special vertex. The modulus is trivial on
  `M' ∩ K`, `Ξ^{M'}` is right invariant under it, and `σ₀(z κ) = σ₀(z)` for `κ ∈ K` (I.1,
  p. 242).

For `e ≥ d'`, these give

`δ_{P̄'}(z)^{1/2} Ξ^{M'}(m z) (1 + σ(m z))^{-e} ≤ C'_m δ_{P̄'}(m_u)^{1/2} Ξ^{M'}(m_u) (1 + σ₀(u))^{d' - e}`,

where `C'_m = C_m (1 + σ(m⁻¹))^{e} A^{e} C^{e - d'}` and `m_u` is any Levi factor of `u`.
The right side does not depend on the choice of `m_u`. With `e ≥ d + d'` chosen before
`m`, it is at most `C'_m δ_{P̄'}(m_u)^{1/2} Ξ^{M'}(m_u) (1 + σ₀(u))^{-d}`, which is
integrable by Lemma II.4.3. This function serves as `w`.

**Differences in form.** The statement asks for an integrable majorant `w` instead of the
integrability of the weight at chosen Iwasawa coordinates. Coordinates chosen by
`Classical.choose` fix `m_{P̄'}(u)` only up to `M' ∩ K`. The Lean height `σ` need not be
invariant under `M' ∩ K` (see Heights; it is invariant when `ρ(K) ⊂ GL_N(O)`). The weight
read at such coordinates therefore need not be measurable, while the majorant form is
independent of every choice. The majorant form is all that Waldspurger's
dominated-convergence argument uses. The exponent `e` is uniform in `m`, as in the source;
the majorant depends on `m`.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082):
proof of Proposition VI.4.1(ii), printed p. 310; section VI.3, the seminorms `ν^M` on
p. 302, the definition of `f^w_{φ,ψ}` on p. 303 and the bound (5) on p. 304; I.1, the
compact `K` and its Levi traces on p. 240 and the height `σ` on p. 242; Lemma II.1.2,
p. 251; the definition of `Ξ^M` in II.1, p. 252; Lemma II.3.4, p. 256; Lemma II.4.3,
p. 261; the remark after Proposition II.4.5, p. 263; Lemma III.5.1, p. 269.
