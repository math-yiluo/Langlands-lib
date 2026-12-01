# Basic properties of the regularized inner product of truncated automorphic forms

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement`, namespace
`Langlands.Global`. It states one proposition, `RegularizedTruncatedInnerProductBasicStatement`,
and proves nothing. Imports:

- `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`, for Lapid's `ω`-twisted integrals
  `twistedTruncatedInnerProduct`, their convergence `IsTwistedTruncatedInnerProductConvergent`,
  the values of their meromorphic continuation `HasRegularizedTruncatedInnerProduct` and the
  regularized value `regularizedTruncatedInnerProduct` (namespace
  `Langlands.Global.ArthurTruncation`), and `IsHolomorphicInCoordinatesOn`;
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
  `n + 9`), §5.2, printed p.320: for `T` sufficiently regular in the positive Weyl chamber of
  `𝔞_0^G` (the convention fixed on printed p.318), the integral `I_G(φ, ψ, T, ω)` converges when
  `Re(ω + E_P(φ) + E_P(ψ)) ⊆ 𝔞_{P,−}^*` for all `P` and has a meromorphic continuation in `ω`
  with hyperplane singularities; the integrals `I_P(φ, ψ, χ_C, T, ω)` for `φ, ψ ∈ 𝒜_P` are
  treated "as before". §5.1, printed pp.318–319, gives the analogous statements for the
  integrals of one form, obtained from the Iwasawa decomposition and explicit integrals of
  exponential polynomials over cones. Lemma 5, printed p.321, and its application in §7,
  printed p.324, use the regularized integrals `I_P(φ, ψ, τ̂_P, T, ω)` with the properties
  stated here.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula,
  and Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (printed page `n` is PDF page
  `n + 12`), Proposition 13.2(a), printed p.71: truncated forms are rapidly decreasing; it is
  used below for the Levi components, as in `RelativeTruncationRapidDecayStatement`.

Provenance: derived. Lapid uses these properties of the regularized integrals without stating
them separately: the uniqueness of the continued value, its holomorphy off the singular set, its
agreement with the integral where the integral converges, and its sesquilinearity, which he
uses when he applies the regularized integrals to linear combinations of forms. Lapid's
assertions about the two-form integrals (convergence for `Re ω` in a cone, meromorphic
continuation with hyperplane singularities) are made for `T` sufficiently regular in the
positive Weyl chamber of `𝔞_0^G`, the convention fixed on printed p.318, just before
Proposition 3. The statement below does not assert them. Its first part quantifies over every
`T ∈ 𝔞_0`: wherever clauses (value), (open), (holomorphic) and (convergence) need a value of the
continuation, they assume one (a witness of `HasRegularizedTruncatedInnerProduct`), and then
they follow for any `T` from the analysis on the tube of absolute convergence described under
*Why it is true*. The sesquilinearity clause is stated only for `T` beyond a threshold `c₀`.
There the rapid decay of relatively truncated forms on Siegel sets (stated in the Library as
`RelativeTruncationRapidDecayStatement`) gives finitely many pairs of forms a common region of
convergence. This is also the range of `T` in which Lapid applies Lemma 5.

The cone is fixed as `χ_C = τ̂_P`, as in `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`:
on `𝔞_P^G`, `τ̂_P` is the characteristic function of the open simplicial cone spanned by the
coroots `α^∨`, `α ∈ Δ_P`, and the `Q`-term of `twistedTruncatedInnerProduct` is Lapid's
`Q`-term of `I_P(φ, ψ, χ_C, T, ω)`,
`∫_{Q(F) \ G(𝔸)¹} Λ^{T,Q}φ \overline{Λ^{T,Q}ψ} e^{⟨ω, H_Q⟩} τ_Q^P(H_Q − T) τ̂_P(H_P − T)`.
The products of the two relative truncations agree with Lapid's. Each of the Library's relative
truncations differs from the display on Lapid's printed p.312 by the real sign
`(−1)^{dim 𝔞_Q^G}`, which cancels in the product; see the page of the definitions module.
Clause (value) below is what makes the regularized value well defined: the definition
`regularizedTruncatedInnerProduct` chooses a value, and the clause says that every value of a
continuation agrees with that choice.

## The statement

`RegularizedTruncatedInnerProductBasicStatement` quantifies over: a number field `F`; a
connected reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν`
(`hν`); reflection data `D`; the bijectivity `hρ` of the restriction of characters of the
minimal standard parabolic to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (maximal compact, Iwasawa for the
minimal standard parabolic, `hK₀`, Iwasawa for every standard parabolic, compatible with every
positive torus setup); a closed matrix embedding `rho : G → GL_N`; a smooth structure `hsmooth`
of relative dimension `d`; a Haar measure `μ₁` on `G(𝔸)¹`; a set `SP ⊆ simpleFinset ν hG hi`
(the standard parabolic `P = 𝓕.finsetIndex SP` of `𝓕 = ofMaximalSplitTorus hG i hi ν hν`); and
`T ∈ V T`. Write `K_∞ = K ∩ G(F_∞)`, `𝒜_P` for the functions `φ` with
`𝓕.IsAutomorphicOn hsmooth K_∞ rho P φ` (automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)`), and
`I_P(φ, ψ, ω)` for `regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP T φ ψ ω`. A set of
`ω ∈ 𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` is called open if its preimage under every complex linear
isomorphism `e : ℂⁿ ≃ 𝔞_{0,ℂ}^*` is open.

The conclusion: there is a threshold `c₀ ∈ ℝ`, chosen after `μ₁` and before `SP` and `T`, such
that for all `SP` and `T` as above the following conjunction holds.

1. For all `φ, ψ ∈ 𝒜_P`, with `E` the set of `ω₀` such that
   `HasRegularizedTruncatedInnerProduct … SP T φ ψ ω₀ v` for some `v`:
   - *(value)* if `HasRegularizedTruncatedInnerProduct … ω₀ v`, then `I_P(φ, ψ, ω₀) = v`;
   - *(open)* `E` is open;
   - *(holomorphic)* `ω ↦ I_P(φ, ψ, ω)` is holomorphic on `E` in linear coordinates
     (`IsHolomorphicInCoordinatesOn`);
   - *(convergence)* if `HasRegularizedTruncatedInnerProduct … ω₁ v₁` for some `ω₁` and `v₁`
     (the continuation exists), `W` is open, `ω₀ ∈ W` and the integrals converge at every point
     of `W` (`IsTwistedTruncatedInnerProductConvergent`), then
     `HasRegularizedTruncatedInnerProduct … ω₀ (twistedTruncatedInnerProduct … ω₀)`.
2. *(sesquilinearity)* If `c₀ < α(T)` for every simple relative root `α`
   (`simpleRelativeRoots i ν`), then for all `m, m' : ℕ`, families `φ_a ∈ 𝒜_P` (`a < m`) and `ψ_b ∈ 𝒜_P`
   (`b < m'`), scalars `c_a`, `c'_b`, a point `ω₀` and values `v_{ab}` with
   `HasRegularizedTruncatedInnerProduct … φ_a ψ_b ω₀ v_{ab}` for all `a`, `b`,
   `HasRegularizedTruncatedInnerProduct … (∑_a c_a φ_a) (∑_b c'_b ψ_b) ω₀
   (∑_a ∑_b c_a \overline{c'_b} v_{ab})`.

In particular, by (value) and (convergence), once the continuation exists, `I_P(φ, ψ, ω₀)` is the
absolutely convergent integral whenever the integrals converge on an open neighbourhood of `ω₀`.
The existence of the continuation itself (the theorem of Jacquet–Lapid–Rogawski) is not part of
this statement.

## Why it is true

The following outline explains the statement; it is not proved here. Fix `φ, ψ ∈ 𝒜_P`.

- *Invariance and measurability.* For `Q ⊆ P` the relative truncations `Λ^{T,Q}φ`, `Λ^{T,Q}ψ` and
  the height `H_Q` are left `Q(F)`-invariant, so each integrand is a function on
  `Q(F) \ G(𝔸)¹`.
- *Convergence region.* Write the `Q`-integrand as `J_Q(ω, x) = A_Q(x) e^{⟨ω, H_Q(x)⟩}`, with
  `A_Q` independent of `ω`. Since `|e^{⟨ω, H⟩}| = e^{⟨Re ω, H⟩}`, the absolute value of the
  integrand at `ω` equals the absolute value of the integrand at `Re ω`:
  `|J_Q(ω, x)| = |J_Q(Re ω, x)| = |A_Q(x)| e^{⟨Re ω, H_Q(x)⟩}`. So the set `C` of points of
  absolute convergence is a tube `{ω : Re ω ∈ C_ℝ}`, and `C_ℝ` is convex by the convexity of the
  exponential. Hence the interior of `C` is connected, contains every open set on which the
  integrals converge, and the integrals are holomorphic on it (differentiation under the
  integral sign). This uses nothing about `T`.
- *Continuation.* This step is Lapid's, for `T` sufficiently regular; it is not asserted here
  and the clauses do not depend on it. By the Iwasawa decomposition, the `Q`-term is an integral
  over a cone in
  `𝔞_Q^G` of `e^{⟨ω − 2ρ_Q, X⟩}` against the fibre integral
  `∫_K ∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q}φ(e^X m k) \overline{Λ^{T,Q}ψ(e^X m k)} dm dk`, which is an
  exponential polynomial in `X` (the same mechanism as Lapid's (11) for `M_Q`). The cone
  integrals of exponential polynomials are rational functions of `ω` times exponentials, so
  the integrals have a meromorphic continuation to all of `𝔞_{0,ℂ}^*` with singularities along
  finitely many hyperplanes.
- *Gluing.* If some `I` with domain of holomorphy `U` witnesses a value at `ω₁`, then `I` agrees
  with the integrals on a nonempty open subset of the interior `C°` of `C`. On the connected
  open set `C°`, `I` is meromorphic and the integrals are holomorphic; by the uniqueness of
  meromorphic functions on a connected open set they agree as meromorphic functions, hence at
  every point of the common holomorphy domain `C° ∩ U`. The function equal to the integrals on
  `C°` and to `I` elsewhere is therefore meromorphic with domain of holomorphy `U ∪ C°`, and it
  agrees with the integrals on `W ⊆ C°`. This gives (convergence).
- *Uniqueness.* Any function `I` in `HasRegularizedTruncatedInnerProduct` is, on its domain of
  holomorphy, the restriction of one meromorphic function on `ℂⁿ` (the local quotients in the
  definition of meromorphy determine it). Two such functions `I₁`, `I₂`, with domains of
  holomorphy `U₁`, `U₂`, agree with the integrals on the common holomorphy domains `C° ∩ U₁` and
  `C° ∩ U₂` (as under *Gluing*), hence with each other on the nonempty open set `C° ∩ U₁ ∩ U₂`.
  By the uniqueness of meromorphic functions on the connected space `ℂⁿ` they agree at every
  point of `U₁ ∩ U₂`. This gives (value); (open) and (holomorphic) follow, since every point of
  the domain of holomorphy `U` of some `I` lies in `E` and `I_P = I` on `U`.
- *Sesquilinearity.* The relative truncation is linear, so the integrands are sesquilinear.
  For `T` beyond the threshold of the rapid decay of relatively truncated forms on Siegel sets
  (Arthur 2005, Proposition 13.2(a), for the Levi components), for every pair of forms the
  integrals converge when `Re ω` is sufficiently regular in the negative chamber: on a Siegel
  set for `Q` the truncated forms decay rapidly in the directions of `𝔞_0^Q`, and `τ_Q^P τ̂_P`
  confines `H_Q − T_Q` to a cone on which `e^{⟨Re ω, H_Q⟩}` decays exponentially. So finitely
  many pairs have a common nonempty open region of convergence, on which the integral of the
  combination is the combination of the integrals; the continuation of the combination is the
  combination of the continuations.

## Use

These properties are the interface between the definition of the regularized integrals and
Lapid's Lemma 5: they identify the regularized value with the convergent integral, allow the
identity theorem to be applied, and allow sums over the components of the forms.

## Scope

The statement concerns the cone `χ_C = τ̂_P` and the canonical family `ofMaximalSplitTorus`. It
does not describe the singular set and gives no formula for the continuation. Nothing is proved
here.
