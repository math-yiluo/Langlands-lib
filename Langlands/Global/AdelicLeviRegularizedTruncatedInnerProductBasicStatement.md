# Basic properties of the regularized Levi integral of truncated automorphic forms

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasicStatement`, namespace
`Langlands.Global`. It states one proposition, `LeviRegularizedTruncatedInnerProductBasicStatement`,
and proves nothing. Imports:

- `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, for the `ω`-twisted Levi
  integrals `leviTwistedTruncatedInnerProduct`, their convergence
  `IsLeviTwistedTruncatedInnerProductConvergent`, the values of their meromorphic continuation
  `HasRegularizedLeviTruncatedInnerProduct` and the regularized value
  `regularizedLeviTruncatedInnerProduct` (namespace `Langlands.Global.ArthurTruncation`), and,
  through its imports, `IsHolomorphicInCoordinatesOn`;
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup used there;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` and its automorphic forms
  `IsAutomorphicOn`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `StandardParabolicFamily.finsetIndex`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`). §5.2, printed p.320: for automorphic forms and `T` sufficiently regular in the
  positive Weyl chamber (the convention fixed on printed p.318, just before Proposition 3), the
  integral `I^G(φ, ψ, T, ω)` converges when `Re(ω + E_P(φ) + E_P(ψ)) ⊆ 𝔞_{P,−}^*` for all `P`
  (`E_P(φ)` the multiset of exponents of the constant term `φ_P`, §2, printed p.311). It has a
  meromorphic continuation in `ω` with hyperplane singularities along
  `⟨ω + λ + \overline{μ}, ϖ^∨⟩ = 0` for `P ⊇ P_0`, `λ ∈ E_P(φ)`, `μ ∈ E_P(ψ)` and `ϖ ∈ Δ̂_P`,
  where `\overline{μ}` is the complex conjugate of `μ`. §5.1, printed pp.318–319, gives the
  analogous statements for the integrals of one form, obtained from the Iwasawa decomposition
  and explicit integrals of exponential polynomials over cones. §7, printed p.324, uses the same
  integral `I^{M_Q}` for the Levi component `M_Q` of a standard parabolic subgroup `Q`, through
  values of its continuation at points off these singular hyperplanes.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula,
  and Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (printed page `n` is PDF page
  `n + 12`), Proposition 13.2(a), printed p.71: truncated forms are rapidly decreasing; it is
  used below for the Levi components, as in `RelativeTruncationRapidDecayStatement`.

Provenance: derived. Lapid uses these properties of the regularized Levi integrals without
stating them separately: the uniqueness of the continued value, its holomorphy off the singular
set, its agreement with the integral where the integral converges, and its sesquilinearity,
which he uses when he applies the regularized integrals to linear combinations of forms.
Lapid's assertions about the integrals (convergence for `Re ω` in a cone, meromorphic
continuation with hyperplane singularities) are made for `T` sufficiently regular in the
positive chamber. The statement below does not assert them. Its first part quantifies over every
`T ∈ 𝔞_0`: wherever clauses (value), (open), (holomorphic) and (convergence) need a value of the
continuation, they assume one (a witness of `HasRegularizedLeviTruncatedInnerProduct`), and then
they follow for any `T` from the analysis on the tube of absolute convergence described under
*Why it is true*. The sesquilinearity clause is stated only for `T` beyond a threshold `c₀`.
There the rapid decay of relatively truncated forms on Siegel sets (stated in the Library as
`RelativeTruncationRapidDecayStatement`) gives finitely many pairs of forms a common region of
convergence.

The weighted form of the integral is explained on the page of the definitions module. The
integrand is `β(y(m)) · F(m, k)`, where `F` is the product of `m^{−(x + x̄')}`, the two relative
truncations, the twist `e^{ω(H_R − H_Q)}` and the cutoff `τ_R^Q`. For left `U_Q(𝔸)`-invariant
forms with `A_Q`-central exponents `x`, `x'`, the factor `F` is invariant under the split
component `A_Q`, while the weight `β(y(m))` is not. For a Haar measure `μ_M`, decomposing
`m = a m₁` with `a ∈ A_Q`, `m₁ ∈ M_Q(𝔸)¹`, the integral over `a` supplies the scalar `∫ β`; for
`∫ β = 1` the result is Lapid's integral over `M_Q(𝔸)¹`, where the exponent `ω(H_R − H_Q)` is
his `⟨ω, H_R⟩`. For such forms the two relative truncations agree with Lapid's up to a sign:
each differs from Lapid's display (printed p.312, for `M_Q`) by the real sign
`(−1)^{dim 𝔞_R^Q}`, and the two signs cancel in the product. Clause (value) below is what makes the
regularized value well defined: the definition `regularizedLeviTruncatedInnerProduct` chooses a
value, and the clause says that every value of a continuation agrees with that choice.

## The statement

`LeviRegularizedTruncatedInnerProductBasicStatement` quantifies over: a number field `F`; a
connected reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν`
(`hν`); reflection data `D`; the bijectivity `hρ` of the restriction of characters of the minimal
standard parabolic to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (maximal compact, Iwasawa for the
minimal standard parabolic, `hK₀`, Iwasawa for every standard parabolic, compatible with every
positive torus setup); a closed matrix embedding `rho : G → GL_N`; a smooth structure `hsmooth`
of relative dimension `d`; a standard index `S` (the standard parabolic `Q` with
`Δ_0^Q = S.roots`); a Haar measure `μ_M` on `M_Q(𝔸)`; `n`, a linear isomorphism
`e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` and a continuous compactly supported `β : ℝⁿ → ℝ`; parameters
`x, x' ∈ X^*(Q) ⊗ ℂ`; and `T ∈ V T`. Write `K_∞ = K ∩ G(F_∞)`, `𝒜_Q` for the functions `φ` with
`𝓕.IsAutomorphicOn hsmooth K_∞ rho (𝓕.finsetIndex S.1) φ` (automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)`, `𝓕 = ofMaximalSplitTorus hG i hi ν hν`), and `I^{M_Q}(φ, ψ, ω)` for
`regularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM T e β x x' φ ψ ω`. A set of
`ω ∈ 𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` is called open if its preimage under every complex linear
isomorphism `c : ℂ^m ≃ 𝔞_{0,ℂ}^*` is open.

The conclusion: there is a threshold `c₀ ∈ ℝ`, chosen after `hsmooth` and before `S`, `μ_M`,
`e`, `β`, `x`, `x'`, `T` and the forms, such that for all data `S`, `μ_M`, `e`, `β`, `x`, `x'`,
`T` as above the following conjunction holds.

1. For all `φ, ψ ∈ 𝒜_Q`, with `E` the set of `ω₀` such that
   `HasRegularizedLeviTruncatedInnerProduct … φ ψ ω₀ v` for some `v`:
   - *(value)* if `HasRegularizedLeviTruncatedInnerProduct … ω₀ v`, then
     `I^{M_Q}(φ, ψ, ω₀) = v`;
   - *(open)* `E` is open;
   - *(holomorphic)* `ω ↦ I^{M_Q}(φ, ψ, ω)` is holomorphic on `E` in linear coordinates
     (`IsHolomorphicInCoordinatesOn`);
   - *(convergence)* if `HasRegularizedLeviTruncatedInnerProduct … ω₁ v₁` for some `ω₁` and
     `v₁` (the continuation exists), `W` is open, `ω₀ ∈ W` and the integrals converge at every
     point of `W` (`IsLeviTwistedTruncatedInnerProductConvergent`), then
     `HasRegularizedLeviTruncatedInnerProduct … ω₀ (leviTwistedTruncatedInnerProduct … ω₀)`.
2. *(sesquilinearity)* If `c₀ < α(T)` for every simple relative root `α`
   (`simpleRelativeRoots i ν`), then for all `m, m' : ℕ`, families `φ_a ∈ 𝒜_Q` (`a < m`) and
   `ψ_b ∈ 𝒜_Q` (`b < m'`), scalars `c_a`, `c'_b`, a point `ω₀` and values `v_{ab}` with
   `HasRegularizedLeviTruncatedInnerProduct … φ_a ψ_b ω₀ v_{ab}` for all `a`, `b`,
   `HasRegularizedLeviTruncatedInnerProduct … (∑_a c_a φ_a) (∑_b c'_b ψ_b) ω₀
   (∑_a ∑_b c_a \overline{c'_b} v_{ab})`.

In particular, by (value) and (convergence), once the continuation exists,
`I^{M_Q}(φ, ψ, ω₀)` is the absolutely convergent integral whenever the integrals converge on an
open neighbourhood of `ω₀`. The existence of the continuation itself is not part of this
statement.

The parameters `x`, `x'` enter only through the factor `m^{−(x + x̄')}` of the integrand; the
statement does not require them to be the `A_Q`-central exponents of `φ`, `ψ`.

## Why it is true

The following outline explains the statement; it is not proved here. Fix `φ, ψ ∈ 𝒜_Q`.

- *Invariance.* For `R ⊆ Q` the relative truncations `Λ^{T,R}φ`, `Λ^{T,R}ψ`, the projections
  `H_R`, `H_Q` of the height and the factors `β(y(m))`, `m^{−(x + x̄')}` are left
  `(R ∩ M_Q)(F)`-invariant on `M_Q(𝔸)`, so each integrand is a function on
  `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`.
- *Convergence region.* Write the `R`-integrand as
  `J_R(ω, k, m) = A_R(k, m) e^{ω(H_R(m) − H_Q(m))}`, with `A_R` independent of `ω`. Since `|e^{ω(H)}| = e^{(Re ω)(H)}`,
  `|J_R(ω, k, m)| = |J_R(Re ω, k, m)| = |A_R(k, m)| e^{(Re ω)(H_R(m) − H_Q(m))}`. So the set `C` of
  points of absolute convergence is a tube `{ω : Re ω ∈ C_ℝ}`, and `C_ℝ` is convex by the
  convexity of the exponential. Hence the interior `C°` of `C` is connected, contains every open
  set on which the integrals converge, and the integrals are holomorphic on it (differentiation
  under the integral sign). This uses nothing about `T`.
- *Continuation.* This step is Lapid's, for `T` sufficiently regular; it is not asserted here and
  the clauses do not depend on it. By the Iwasawa decomposition of `M_Q` along `R ∩ M_Q`, the
  `R`-term is an integral over a cone in `𝔞_R^Q` of an exponential times a fibre integral which
  is an exponential polynomial (as in Lapid's (11) for `M_R`); the compactly supported weight `β`
  handles the `𝔞_Q`-direction. Cone integrals of exponential polynomials are rational functions
  of `ω` times exponentials, so the integrals have a meromorphic continuation to all of
  `𝔞_{0,ℂ}^*` with singularities along finitely many hyperplanes.
- *Gluing.* If some `I` with domain of holomorphy `U` witnesses a value at `ω₁`, then `I` agrees
  with the integrals on a nonempty open subset of `C°`. On the connected open set `C°`, `I` is
  meromorphic and the integrals are holomorphic; by the uniqueness of meromorphic functions on a
  connected open set they agree as meromorphic functions, hence at every point of the common
  holomorphy domain `C° ∩ U`. The function equal to the integrals on `C°` and to `I` elsewhere is
  therefore meromorphic with domain of holomorphy `U ∪ C°`, and it agrees with the integrals on
  `W ⊆ C°`. This gives (convergence).
- *Uniqueness.* Any function `I` in `HasRegularizedLeviTruncatedInnerProduct` is, on its domain
  of holomorphy, the restriction of one meromorphic function on `ℂⁿ` (the local quotients in the
  definition of meromorphy determine it). Two such functions `I₁`, `I₂`, with domains of
  holomorphy `U₁`, `U₂`, agree with the integrals on `C° ∩ U₁` and `C° ∩ U₂` (as under *Gluing*),
  hence with each other on the nonempty open set `C° ∩ U₁ ∩ U₂`. By the uniqueness of meromorphic
  functions on the connected space `ℂⁿ` they agree at every point of `U₁ ∩ U₂`. This gives
  (value); (open) and (holomorphic) follow, since every point of the domain of holomorphy `U` of
  some `I` lies in `E` and `I^{M_Q} = I` on `U`.
- *Sesquilinearity.* The relative truncation is linear, so the integrands are sesquilinear. For
  `T` beyond the threshold of the rapid decay of relatively truncated forms on Siegel sets
  (Arthur 2005, Proposition 13.2(a), for the Levi components), for every pair of forms the
  integrals converge when `Re ω` is sufficiently regular in the negative chamber of `𝔞_0^Q`: on a
  Siegel set of `M_Q` for `R ∩ M_Q` the truncated forms decay rapidly in the directions of
  `𝔞_0^R`, `τ_R^Q` confines the `𝔞_R^Q`-component of `H_0 − T` to a cone on which
  `e^{(Re ω)(H_R − H_Q)}` decays exponentially, and the weight `β` has compact support in the
  `𝔞_Q`-direction. So finitely many pairs have a common nonempty open region of convergence, on
  which the integral of the combination is the combination of the integrals; the continuation of
  the combination is the combination of the continuations. There are finitely many standard `Q`,
  so one threshold serves all of them.

## Use

These properties let the identity theorem be applied to the regularized Levi integrals and allow
sums over components of forms, as needed when they are compared with Lapid's regularized
integrals `I_Q` and with the inner product of square-integrable forms.

## Scope

The statement concerns the canonical family `ofMaximalSplitTorus`. It does not describe the
singular set and gives no formula for the continuation. Nothing is proved here.
