# The regularized inner product of truncated automorphic forms on a Levi subgroup

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, namespace
`Langlands.Global.ArthurTruncation`. It contains definitions and one small theorem
(`isDiscrete_leviParabolicRationalSubgroup`). It imports
`Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement`, whose import closure provides
the relative truncation `relativeTruncation` and the height `height` (`ArthurTruncation`),
Arthur's characteristic functions `ArthurRelative.tau` and the projections
`ArthurRelative.levelProjection`, `parameterCoordinates` and the conventions of the inner product
`inducedInnerProduct` (`AdelicInducedInnerProduct`), `characterLog`, `parameterPower`,
`parameterConj`, the Haar probability `compactHaarProbability` on a compact subgroup, the
quotient measures `LeftCosetSpace.discreteQuotientMeasure` by discrete subgroups, and
`IsMeromorphicInCoordinatesOn`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`).
  - §5.2, printed p.320, defines for automorphic forms `φ, ψ ∈ 𝒜`
    `I^G(φ, ψ, T, ω) = ∑_P ∫_{P \ G(𝔸)¹} Λ^{T,P}φ(g) \overline{Λ^{T,P}ψ(g)} e^{⟨ω, H_P(g)⟩}
    τ_P(H_P(g) − T) dg`.
    It states that the integral converges if `Re(ω + E_P(φ) + E_P(ψ)) ⊆ 𝔞_{P,−}^*` for all `P`,
    where `E_P(φ)` is the multiset of exponents of the constant term `φ_P` (§2, printed
    p.311). It also states that `I^G` has a meromorphic continuation in `ω` with hyperplane
    singularities along `⟨ω + λ + \overline{μ}, ϖ^∨⟩ = 0` for `P ⊇ P_0`, `λ ∈ E_P(φ)`,
    `μ ∈ E_P(ψ)` and `ϖ ∈ Δ̂_P`, where `\overline{μ}` is the complex conjugate of `μ` (it comes
    from the conjugated factor `\overline{Λ^{T,P}ψ}`), so the continuation can be singular at a
    given `ω`. For square-integrable `φ`, `ψ`, §5.2 states
    that `I^G` is holomorphic near `ω = 0`. Throughout, `T` is sufficiently regular in the
    positive Weyl chamber of `𝔞_0^G` (the convention fixed on printed p.318, just before
    Proposition 3).
  - §7, printed p.324, applies the same construction to the Levi component `M_Q` of a standard
    parabolic subgroup `Q`: the terms of `J_1(T, ω)` contain
    `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` for functions `φ`, `ψ` on `G(𝔸)` (constant terms of
    Eisenstein series along `Q`), restricted to `M_Q(𝔸)`.
  - §2, printed pp.311–312, fixes the Haar measures and the relative truncation operators
    `Λ^{T,P}φ(g) = ∑_{P_0 ⊆ Q ⊆ P} (−1)^{dim 𝔞_Q^G} ∑_{γ ∈ Q \ P} φ_Q(γ g) τ̂_Q^P(H_Q(γ g) − T)`.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.

Provenance: derived. The module writes Lapid's `I^{M_Q}`, integrated over `K`, in the weighted
form of the Library's inner product `(·,·)_Q` (`inducedInnerProduct`), and makes "the value of the
meromorphic continuation" precise in the same way as
`Langlands.Global.AdelicRegularizedTruncatedInnerProduct` does for `I_P`.

## Definitions

Fix a number field `F`, `G`, a torus `T` with `i : T → G` and a cocharacter `ν`. Standard
parabolic subgroups are indexed by sets `J` of characters, with `Standard.parabolicHom i ν J :
P_J → G`, Levi component `Standard.leviScheme i ν J` and `Standard.leviToParabolic i ν J :
M_J → P_J`.

- `leviParabolicRationalSubgroup i ν JR JQ`: the subgroup of `M_Q(𝔸)` (`Q = P_{JQ}`) of rational
  points of `M_Q` whose image in `G(𝔸)` (under `M_Q → Q → G`) lies in the image of `R(F)`,
  `R = P_{JR}`: that is, `rationalSubgroup F M_Q` intersected with the preimage of
  `parabolicRationalImage (Standard.parabolicHom i ν JR)`. For `R ⊆ Q` it is the group of
  rational points `(R ∩ M_Q)(F)` of the standard parabolic subgroup `R ∩ M_Q` of `M_Q`; for
  `R = Q` it is all of `M_Q(F)`.
- `isDiscrete_leviParabolicRationalSubgroup`: it is discrete, as a subgroup of the discrete
  subgroup `rationalSubgroup F M_Q` (`isDiscrete_rationalSubgroup`).
- `leviParabolicQuotientMeasure i ν JR JQ μM`: for a measure `μ_M` on `M_Q(𝔸)`, the measure
  `LeftCosetSpace.discreteQuotientMeasure` on `(R ∩ M_Q)(F) \ M_Q(𝔸)`, the push-forward of the
  restriction of `μ_M` to a chosen Borel fundamental domain. When `μ_M` is invariant under left
  translation by `(R ∩ M_Q)(F)`, in particular when `μ_M` is a Haar measure, the result does not
  depend on the fundamental domain (`LeftCosetSpace.discreteQuotientMeasure_eq`); for other
  measures it can.

Now fix also `hG`, `hi`, reflection data `D`, a subgroup `K` with `hK : IsIwasawaCompact …` for the
minimal standard parabolic, and `hρ`; write `H_0 = height hi hK hρ : G(𝔸) → 𝔞_0 = V T`. For finite
sets `SR`, `SQ` of characters, `Tp ∈ V T`, a linear isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, a weight
`β : ℝⁿ → ℝ`, parameters `x, x' ∈ X^*(Q) ⊗ ℂ`, `ω : V T →ₗ[ℝ] ℂ` and functions `φ`, `ψ` on
`G(𝔸)`, write `g = m` for the image in `G(𝔸)` of `m ∈ M_Q(𝔸)`:

- `leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ k m` is
  `β(y(m)) · m^{−(x + x̄')} · Λ^{T,R}φ(g k) · conj(Λ^{T,R}ψ(g k)) · exp(ω(H_R(g) − H_Q(g))) ·
  τ_R^Q(H_0(g) − T)`, where `y(m) = parameterCoordinates F Q e (characterLog F Q m)` are the
  coordinates dual to `e` of `H_Q(m) ∈ 𝔞_Q`, `m^λ = parameterPower`, `x̄' = parameterConj x'`,
  `Λ^{T,R} = relativeTruncation hG hi D hK hρ SR Tp`,
  `H_R(g) = ArthurRelative.levelProjection … SR (H_0(g))` (likewise `H_Q`) and
  `τ_R^Q = ArthurRelative.tau … SR SQ`. Two remarks on the truncation:
  - `relativeTruncation` is the relative truncation of a function on `G(𝔸)`, a sum over
    `R' ⊆ R` and `δ ∈ R'(F) \ R(F)` of constant terms along `R'`. Lapid's `I^{M_Q}` uses the
    relative truncation along `R ∩ M_Q` of the function `m ↦ φ(m k)` on `M_Q(𝔸)`. When `φ` is
    left invariant under `U_Q(𝔸)` (as are the forms in `𝒜_Q` to which Lapid applies
    `I^{M_Q}`), the two agree on `M_Q(𝔸) k` up to the sign `(−1)^{dim 𝔞_R^Q}` of the next
    remark. Indeed, for `R' ⊆ R ⊆ Q` one has `R'(F) \ R(F) ≅ (R' ∩ M_Q)(F) \ (R ∩ M_Q)(F)`,
    the unipotent radical of `R'` is that of `R' ∩ M_Q` times `U_Q`, so the constant term along
    `R'` of such a `φ` is its constant term along `R' ∩ M_Q`, and `τ̂_{R'}^R` sees the same
    component of the height; only the signs of the summands differ.
  - The sign of the `R'`-summand of `relativeTruncation` is Arthur's `(−1)^{dim 𝔞_{R'}^R}`,
    while Lapid's display on printed p.312, applied to `M_Q`, has `(−1)^{dim 𝔞_{R'}^Q}`. Since
    `dim 𝔞_{R'}^Q = dim 𝔞_{R'}^R + dim 𝔞_R^Q`, each of the two truncations differs from Lapid's
    by the same real sign `(−1)^{dim 𝔞_R^Q}`, which does not depend on `R'`. The two signs
    cancel in the sesquilinear product `Λ^{T,R}φ · conj(Λ^{T,R}ψ)`, so this product is the one
    in Lapid's integrand.
- `leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω` is the sum over
  `SR ⊆ SQ` of the iterated Bochner integrals over `k ∈ K` (for `compactHaarProbability`) and over
  `(R ∩ M_Q)(F) \ M_Q(𝔸)` (for `leviParabolicQuotientMeasure … μM`) of the integrand evaluated at a
  representative `q.out` of each coset. An integral of a non-integrable function is `0`.
- `IsLeviTwistedTruncatedInnerProductConvergent … ω`: for every `SR ⊆ SQ` the integrand is
  integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` for the product measure.
- `HasRegularizedLeviTruncatedInnerProduct … ω₀ v`: there are a function `I` on
  `𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` and sets `U`, `W` with
  - `IsMeromorphicInCoordinatesOn I U`: in every complex linear coordinate system, `I` is
    meromorphic with domain of holomorphy `U` (open and dense);
  - `ω₀ ∈ U` and `I ω₀ = v`;
  - `W` nonempty and open in every complex linear coordinate system;
  - on `W` the integrals converge (`IsLeviTwistedTruncatedInnerProductConvergent`) and
    `I = leviTwistedTruncatedInnerProduct`.
- `regularizedLeviTruncatedInnerProduct … ω₀`: a chosen `v` with
  `HasRegularizedLeviTruncatedInnerProduct … ω₀ v` if one exists, and `0` otherwise.

## Correspondence with the source

- *The weighted form.* Lapid integrates over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` and uses the exponent
  `e^{⟨ω, H_R(m)⟩}`, where `H_R(m) ∈ 𝔞_R^Q` for `m ∈ M_Q(𝔸)¹`. The module integrates over all of
  `M_Q(𝔸)`, as `inducedInnerProduct` does, and its integrand is `β(y(m)) · F(m, k)`. Here
  `F(m, k)` is the product of the inverse central character factor `m^{−(x + x̄')}`, the two
  relative truncations, the height twist `e^{ω(H_R(m) − H_Q(m))}` and the cutoff
  `τ_R^Q(H_0(m) − T)`.
  - *`F` is `A_Q`-invariant.* Suppose `φ(a g) = a^x φ(g)` and `ψ(a g) = a^{x'} ψ(g)` for `a` in
    the split component `A_Q` and `φ`, `ψ` are left `U_Q(𝔸)`-invariant. Then `F(a m, k) =
    F(m, k)`: the constant terms along `R' ⊆ Q` transform under the central `a` like `φ` and
    `ψ`; the cutoffs `τ̂_{R'}^R` and `τ_R^Q` and the difference `H_R − H_Q` (the
    `𝔞_R^Q`-component of `H_R`) do not change under `H_0 ↦ H_0 + H_Q(a)`; and `a^{−(x + x̄')}`
    cancels `a^x \overline{a^{x'}}`.
  - *The weight is not.* Since `y(a m) = y(a) + y(m)`, the weight becomes `β(y(a) + y(m))`, so
    the full integrand `β(y(m)) · F(m, k)` is in general not `A_Q`-invariant.
  - *Recovering Lapid's integral.* Let `μ_M` be a Haar measure on `M_Q(𝔸)` and decompose
    `M_Q(𝔸) = A_Q × M_Q(𝔸)¹`, `m = a m₁`, with compatible Haar measures: on `A_Q ≅ 𝔞_Q` the
    Lebesgue measure `dy` of the coordinates `y(a)` dual to `e`, and on `M_Q(𝔸)¹` the quotient
    `μ_M / dy`. The group `(R ∩ M_Q)(F)` lies in `M_Q(𝔸)¹` and `A_Q` is central in `M_Q(𝔸)`, so
    the quotient `(R ∩ M_Q)(F) \ M_Q(𝔸)` decomposes in the same way. Since `y(m₁) = 0`, the
    integrand at `a m₁` is `β(y(a)) F(m₁, k)`. When the integral converges absolutely, Fubini's
    theorem lets the integral over `y` supply the scalar `∫ β`, and for `∫ β = 1` what remains
    is the integral of `F` over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` for `μ_M / dy`. There `H_Q = 0`, so
    `m^{−(x + x̄')} = 1` and the exponent is Lapid's `⟨ω, H_R(m)⟩`: this is the norm-one
    integral of §5.2 for `M_Q`, as used in §7.
  - *The `Q`-term.* For `R = Q` one has `(R ∩ M_Q)(F) = M_Q(F)`, `τ_Q^Q = 1` and the exponent
    vanishes. For `x = x' = ρ_Q`, so that `x + x̄' = 2ρ_Q` is the modulus parameter, the
    `Q`-term is the inner product `(Λ^{T,Q}φ, Λ^{T,Q}ψ)_Q` of `inducedInnerProduct`.
- *Meromorphic continuation.* For automorphic forms and sufficiently regular `T`, Lapid's
  `I^{M_Q}(φ, ψ, T, ω)` at an `ω` outside the convergence region is the value of the meromorphic
  continuation of the convergent integral, at points where that continuation is holomorphic.
  `HasRegularizedLeviTruncatedInnerProduct` says that `v` is such a value: some meromorphic
  function holomorphic at `ω₀` takes the value `v` there and agrees with the absolutely
  convergent integrals on a nonempty open set. It is defined for arbitrary functions `φ`, `ψ`
  and every `T`; it simply has no witness when these requirements fail, and
  `regularizedLeviTruncatedInnerProduct` is then `0`. The parameter space `𝔞_{0,ℂ}^*` has no
  chosen topology, so openness and meromorphy are required in every complex linear coordinate
  system, as in `IsMeromorphicInCoordinatesOn`.
- *Uniqueness.* The definition alone does not show that two such values agree, so
  `regularizedLeviTruncatedInnerProduct` makes a choice. For `φ, ψ ∈ 𝒜_Q` the value is unique:
  the integrand depends on `ω` only through `e^{ω(H_R − H_Q)}`, of absolute value
  `e^{(Re ω)(H_R − H_Q)}`, so the set of absolute convergence is a tube over a convex set of real
  parts (by convexity of the exponential); its interior is connected and contains every open `W`
  on which the integrals converge, and the integrals are holomorphic there. A meromorphic
  function that agrees with them on a nonempty open subset agrees with them at every point of
  that interior where it is holomorphic, so two such functions agree at every point where both
  are holomorphic. This module does not prove it.
- *Measures.* Lapid integrates over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` for the quotient of a Haar measure
  (§2, printed p.311) by the counting measure on `(R ∩ M_Q)(F)`. When `μ_M` is a Haar measure on
  `M_Q(𝔸)`, `leviParabolicQuotientMeasure … μM` is the corresponding quotient measure on
  `(R ∩ M_Q)(F) \ M_Q(𝔸)`. The definition accepts any measure `μ_M`, and then it is only the
  push-forward of the restriction of `μ_M` to the chosen Borel fundamental domain, which need not
  be independent of that domain.
- *Representatives.* The integrand is evaluated at `q.out`. Take `ν` generic, so that the index
  sets `SR ⊆ SQ` describe standard parabolic subgroups `R ⊆ Q`, and `φ`, `ψ` left invariant
  under `Q(F)`. Then the relative truncations `Λ^{T,R}φ`, `Λ^{T,R}ψ` are left `R(F)`-invariant,
  the projections `H_R`, `H_Q` of the height are left `R(F)`-invariant, and the cutoff
  `τ_R^Q(H_0 − T)` depends on `H_0` only through `H_R`; the factors `β(y(m))` and
  `m^{−(x + x̄')}` only depend on `H_Q(m)`, which is invariant under `M_Q(F)`. So the integrand
  does not depend on the representative.
- *The variable `T`.* `T` ranges over `𝔞_0 = V T`; `τ_R^Q` only sees the component of its
  argument in `𝔞_R^Q`, and the characteristic functions inside the relative truncations only
  see components in `𝔞_{R'}^R`. Lapid takes `T` sufficiently regular in the positive chamber;
  the definitions make sense for every `T`, and the statements that use them say which `T` they
  concern.

## Scope

The module defines the objects; it proves only the discreteness of `(R ∩ M_Q)(F)`. It contains no
statement about the convergence of the integrals or the existence or uniqueness of the
continuation.
