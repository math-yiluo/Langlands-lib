# Factorization of the regularized integral `I_Q` through the Levi integral `I^{M_Q}`

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationStatement`, namespace
`Langlands.Global`. It states one proposition,
`RegularizedTruncatedInnerProductFactorizationStatement`, and proves nothing. Imports:

- `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`, for the values
  `HasRegularizedTruncatedInnerProduct` of the meromorphic continuation of Lapid's integrals
  `I_P(φ, ψ, τ̂_P, T, ω)` over `G(𝔸)¹`;
- `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, for the values
  `HasRegularizedLeviTruncatedInnerProduct` of the meromorphic continuation of the Levi integrals
  `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`;
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup and, through its imports, the normalizations of
  `LocalTruncatedEisensteinInnerProductStatement`: `corootVector`, `corootCovolume`,
  `parameterConj`, `halfModulusParameter`, `IsIwasawaCompatibleMeasure`,
  `RestrictionSplitCentre.canonicalSubgroup`;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction` and
  `Langlands.Global.AdelicHarishChandraDecomposition`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus`, its automorphic forms `IsAutomorphicOn` and
  `finsetIndex`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`).
  - §5.2, printed p.320: the `ω`-twisted integrals `I_P(φ, ψ, χ_C, T, ω)` of truncated forms
    over `Q \ G(𝔸)¹` (`Q ⊆ P`) and their analogue `I^G` for a reductive group, their convergence
    for `Re ω` in a cone and their meromorphic continuation in `ω` with hyperplane
    singularities. Throughout, `T ∈ 𝔞_0^G` is sufficiently regular in the positive Weyl chamber
    (the convention fixed on printed p.318, just before Proposition 3). For `I^G` the singular
    hyperplanes are `⟨ω + λ + \overline{μ}, ϖ^∨⟩ = 0` (`P ⊇ P_0`, `λ ∈ E_P(φ)`, `μ ∈ E_P(ψ)`,
    `ϖ ∈ Δ̂_P`, and `\overline{μ}` the complex conjugate of `μ`).
  - Lemma 5 (2), printed p.321: the dependence of `I_P(φ, ψ, χ_C, T, ω)` on `T` is described
    outside the singular hyperplanes. Remark 1 on the same page gives a square-integrable form
    `φ` on `G_2` for which the term `∫^*_{P \ G(𝔸)¹} |φ_P|² τ̂_P(H_P − T)`, the value at `ω = 0`
    of `I_P` with the cone cutoff `τ̂_P(H_P − T)`, is not defined; so values of the
    continuation of `I_P` are taken at points where it is holomorphic.
  - §7, printed p.324: the term
    `J_1(T, ω) = ∑_Q (−1)^{dim 𝔞_Q^G} I_Q(M_Q(φ(λ), λ), M_Q(φ'(λ'), λ'), τ̂_Q, T, ω)` is written,
    for `(λ, λ')` in general position, as the sum over `Q`, `w ∈ Ω(P; Q)` and `w' ∈ Ω(P'; Q)` of
    `∫_K I^{M_Q}(E^Q_{Q_w}(· k, M(w, λ)φ(λ), wλ), E^Q_{Q_{w'}}(· k, M(w', λ')φ'(λ'), w'λ'),
    T, ω) dk × vol(𝔞_Q^G / L_Q) e^{⟨wλ + w'\overline{λ'} + ω, T_Q⟩} /
    ∏_{α ∈ Δ_Q} ⟨wλ + w'\overline{λ'} + ω, α^∨⟩`.
    Each summand pairs two functions on which the split component `A_Q` acts by characters;
    this is the factorization stated here.
  - §5.1, printed pp.318–319, computes the analogous integrals of one form by the Iwasawa
    decomposition and explicit integrals over cones.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II`, printed p.115: the same computation (a change
  of variables with Jacobian the volume of `𝔞_Q^G` modulo the lattice `L_Q` spanned by the
  coroots, then a product of integrals over half lines); `vol(𝔞_Q^G / L_Q)` is `corootCovolume`.

Provenance: derived. Lapid uses the factorization for constant terms of Eisenstein series, in
unitary normalization, and for the combination `J_1` with the sign `(−1)^{dim 𝔞_Q^G}`. The
proposition states it for any `φ, ψ ∈ 𝒜_Q` on which `A_Q` acts by characters `x`, `x'`, with
unnormalized exponents, with the sign moved to the right-hand side, for `T ∈ 𝔞_0` rather than
`𝔞_0^G`, and for values of the meromorphic continuations at a point. These normalizations are
explained below.

## Normalizations

- *Unnormalized exponents.* The forms satisfy `φ(a g) = a^x φ(g)` and `ψ(a g) = a^{x'} ψ(g)` for
  `a ∈ A_Q`, with `x, x' ∈ X^*(Q) ⊗ ℂ` the actual central exponents. Lapid's forms
  `E^Q_{Q_w}(·, M(w, λ)φ(λ), wλ)` are in unitary normalization: `A_Q` acts on them by
  `a ↦ a^{wλ + ρ_Q}`. In the integral over `G(𝔸)¹` the Iwasawa decomposition contributes the
  modulus `δ_Q(a)⁻¹ = a^{−2ρ_Q}`, so the exponential that remains in the `A_Q`-direction is
  `a^{x + x̄' − 2ρ_Q}` (the conjugate because `ψ` enters conjugated). Hence
  `Λ = x + x̄' − 2ρ_Q`, `x̄' = parameterConj x'`, `ρ_Q = halfModulusParameter`; for
  `x = wλ + ρ_Q`, `x' = w'λ' + ρ_Q` it is Lapid's `wλ + w'\overline{λ'}`.
- *The truncation parameter.* Lapid's `T` lies in `𝔞_0^G`. Here `T ∈ 𝔞_0 = V T`. On `G(𝔸)¹` the
  integrand of `I_Q` sees `T` only through the components of `H_0 − T` in `𝔞_R^Q`, `𝔞_{R'}^R` and
  `𝔞_Q^G`, so it depends on `T` only through `T^G = T − T_G`, where
  `T_G = ArthurRelative.levelProjection … (simpleRelativeRoots i ν) T` is the projection to `𝔞_G`;
  the Levi integral depends on `T` only through its components in `𝔞_0^Q`. Lapid's `T_Q` is the
  projection of `T^G` to `𝔞_Q`, and `⟨Λ + ω₀, T_Q⟩ = ex(T − T_G)`, with `ex` as below.
- *The sign.* Lapid's term is `(−1)^{dim 𝔞_Q^G} I_Q`, and `dim 𝔞_Q^G = |Δ_Q| = |Δ_0 ∖ Δ_0^Q|`.
  Each of the `|Δ_Q|` half-line integrals is `∫_0^∞ e^{t ex(α^∨)} dt = −ex(α^∨)⁻¹` (for
  `Re ex(α^∨) < 0`), so `I_Q` itself carries `(−1)^{|Δ_0 ∖ Δ_0^Q|}` in front of Lapid's
  expression, which is the sign in the statement.
- *Measures.* `I_Q` is integrated against the quotient of a Haar measure `μ₁` on `G(𝔸)¹`, and
  `dg = dμ₁ · dy` with `y` the coordinates of `H_G` in the basis `c` of `𝔞_G`. The Levi integral is
  integrated over `M_Q(𝔸)` against the Haar measure `μ_M`, compatible with `dg` for the Iwasawa
  decomposition `G(𝔸) = U_Q(𝔸) M_Q(𝔸) K` (`IsIwasawaCompatibleMeasure`), and the weight `β` in
  the coordinates dual to `e`. With these choices the measure on `𝔞_Q^G` that appears is the
  quotient of Lebesgue measure on `𝔞_Q` (coordinates dual to `e`) by Lebesgue measure on `𝔞_G`
  (basis `c`), and `corootCovolume hG hi ν D S e c` is the volume of `𝔞_Q^G / L_Q` for it.

## The weighted Levi integral and the regularized values

The Levi integral of `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct` is taken over
`(R ∩ M_Q)(F) \ M_Q(𝔸)` rather than Lapid's `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`. Its integrand is
`β(y(m)) · F(m, k)`: the weight `β` of the coordinates `y(m)` of `H_Q(m) ∈ 𝔞_Q`, times the
product `F` of `m^{−(x + x̄')}`, the two relative truncations, the twist `e^{ω(H_R − H_Q)}` and
the cutoff `τ_R^Q`. For the forms of the statement, `A_Q` acts on the truncated forms by `x` and
`x'`, so `F` is invariant under `A_Q`; the weight is not. Since `μ_M` is a Haar measure,
decomposing `m = a m₁` with `a ∈ A_Q` and `m₁ ∈ M_Q(𝔸)¹` the integral over `a` supplies the
scalar `∫ β = 1`, and the rest is Lapid's integral over `M_Q(𝔸)¹`, where `H_Q = 0` and the
exponent is Lapid's `⟨ω, H_R⟩`. The `R`-terms of `I_Q` and of the Levi integral contain the same
relatively truncated functions `Λ^{T,R}φ`, `Λ^{T,R}ψ` (`relativeTruncation`); the Library's
relative truncation uses Arthur's sign `(−1)^{dim 𝔞_{R'}^R}`, and Lapid's displays (printed p.312,
for `G` and for `M_Q`) differ from it by a sign that cancels in `Λ^{T,R}φ · conj(Λ^{T,R}ψ)`.

The statement concerns values (`HasRegularizedTruncatedInnerProduct`,
`HasRegularizedLeviTruncatedInnerProduct`): a value at `ω₀` is the value of a meromorphic
function, holomorphic at `ω₀`, that agrees with the absolutely convergent integrals on a
nonempty open set. For automorphic forms such a value is unique, because the integrals depend
on `ω` only through `e^{ω(·)}`, so their domain of absolute convergence is a tube over a convex
set, on whose connected interior two continuations must agree; so the regularized values
`regularizedTruncatedInnerProduct` and `regularizedLeviTruncatedInnerProduct`, which choose a
value, are well defined when a value exists. That uniqueness is not part of this statement:
the statement transports each value of the Levi integral to a value of `I_Q`.

## The statement

`RegularizedTruncatedInnerProductFactorizationStatement` quantifies over: `F`, `G`, `i`, `ν`,
`hG`, `hi`, `hν`, `D`, `hρ`, and a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (`hK₀`, and `hK S` for every standard
index `S`); a closed matrix embedding `rho` and a smooth structure `hsmooth`; a basis `c` of
`𝔞_G = relativeCentralDirections i ⊆ 𝔞_0`; a Haar measure `μ₁` on `G(𝔸)¹` and a section `s` of
`H_G` in the coordinates `c` such that Mathlib's Haar measure on `G(𝔸)` is `dμ₁ · dy` (both as
in `LocalTruncatedEisensteinInnerProductStatement`); a standard index `S` (the standard parabolic
`Q`, `Δ_0^Q = S.roots`); a Haar measure `μ_M` on `M_Q(𝔸)` that is `IsIwasawaCompatibleMeasure`
for `K` and `Q`; `n`, a linear isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` and a continuous compactly
supported `β : ℝⁿ → ℝ` with `∫ β = 1`; parameters `x, x' ∈ X^*(Q) ⊗ ℂ`; and functions `φ`, `ψ`
on `G(𝔸)` such that

- `φ`, `ψ` are automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)`
  (`𝓕.IsAutomorphicOn hsmooth K_∞ rho (𝓕.finsetIndex S.1)`, `K_∞ = K ∩ G(F_∞)`);
- `φ(a g) = a^x φ(g)` and `ψ(a g) = a^{x'} ψ(g)` for all `a` in the split component
  `A_Q = RestrictionSplitCentre.canonicalSubgroup F M_Q` and `g ∈ G(𝔸)`, with
  `a^x = parameterPower F Q x a`.

For `T ∈ 𝔞_0` and `ω₀ ∈ 𝔞_{0,ℂ}^*` it defines `Λ = x + parameterConj x' − 2 ρ_Q`
(`ρ_Q = halfModulusParameter F Q`) and, for `H ∈ 𝔞_0`,
`ex(H) = complexParameterPairing Λ (toCharacterDual S.roots H) + ω₀(H_Q)`, with
`H_Q = ArthurRelative.levelProjection … S.roots H`; that is, `ex(H) = ⟨Λ + ω₀, H_Q⟩`. If
`ex(α^∨) ≠ 0` for every `α ∈ Δ_0 ∖ Δ_0^Q` (`α^∨ = corootVector D α`), then for every `v`,

`HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM T e β x x' φ ψ ω₀ v`

implies

`HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ S.1 T φ ψ ω₀
  ((−1)^{|Δ_0 ∖ Δ_0^Q|} · corootCovolume hG hi ν D S e c · exp(ex(T − T_G)) /
   ∏_{α ∈ Δ_0 ∖ Δ_0^Q} ex(α^∨) · v)`,

where `T_G = ArthurRelative.levelProjection … (simpleRelativeRoots i ν) T` is the projection of
`T` to `𝔞_G`. The statement holds for every `T`; it asserts nothing when the Levi integral has no
value at `ω₀`.

## Why it is true

The following outline explains the statement; it is not proved here. Write
`c(ω) = (−1)^{|Δ_Q|} vol(𝔞_Q^G / L_Q) e^{ex_ω(T^G)} / ∏_{α ∈ Δ_Q} ex_ω(α^∨)`, where `ex_ω` is
`ex` with `ω` in place of `ω₀`, and `L(ω)` for the Levi integral.

- *Iwasawa decomposition.* For `R ⊆ Q`, the `R`-term of `I_Q` is an integral over
  `R(F) \ G(𝔸)¹`. Write `g = u a m₁ k` with `u ∈ U_Q(𝔸)`, `a ∈ A_Q` with `H_Q(a) = X ∈ 𝔞_Q^G`,
  `m₁ ∈ M_Q(𝔸)¹` and `k ∈ K`. The integrand is left `U_Q(𝔸)`-invariant and `U_Q(F) \ U_Q(𝔸)` has
  volume `1`; the measure becomes `δ_Q(a)⁻¹ du da dm₁ dk`, with the normalizations described
  under *Measures*.
- *Separation of variables.* By the central exponents, the integrand is `e^{ex_ω(X)}` times the
  integrand of the Levi integral at `m₁ k`: the truncated forms contribute `a^{x + x̄'}`, the
  modulus `a^{−2ρ_Q}`, and `e^{ω(H_R)} = e^{ω(H_R − H_Q)} e^{ω(X)}`, while `τ_R^Q` does not see
  `X`. The factor `τ̂_Q(H_0(g) − T)` is the characteristic function of
  `X ∈ (T^G)_Q + {∑_{α ∈ Δ_Q} t_α α^∨ : t_α > 0}` (the `α^∨` projected to `𝔞_Q^G`, a basis of it).
  Changing variables to the `t_α`, with Jacobian `vol(𝔞_Q^G / L_Q)`, and integrating over the
  half lines (Arthur 1980, printed p.115), one finds: if the Levi integrals converge absolutely
  at `ω` and `Re ex_ω(α^∨) < 0` for all `α ∈ Δ_Q`, then the integrals of `I_Q` converge absolutely
  at `ω` and `I_Q(ω) = c(ω) L(ω)`.
- *The tube of convergence.* The Levi integrand depends on `ω` only through `e^{ω(H_R − H_Q)}`,
  with `H_R − H_Q ∈ 𝔞_0^Q`. So the set `C` where the Levi integrals converge absolutely is a tube
  over a convex set of real parts, its interior `C°` is connected, `L` is holomorphic on `C°`,
  and `C` and `L` are invariant under the shifts `ω ↦ ω + η ∘ H_Q`, `η ∈ 𝔞_{Q,ℂ}^*`. These shifts
  change `ex_ω(α^∨)` by `η(α^∨_Q)`, and the `α^∨_Q`, `α ∈ Δ_Q`, are linearly independent, so they
  can make all `Re ex_ω(α^∨)` negative.
- *Continuation.* Let `I`, with domain of holomorphy `U ∋ ω₀`, give the value `v` of the Levi
  integral at `ω₀`, agreeing with `L` on a nonempty open `W ⊆ C°`. Since `I` is meromorphic, `L`
  is holomorphic on the connected set `C°` and they agree on `W`, `I = L` on `C° ∩ U`. The function
  `c` is meromorphic and holomorphic off the hyperplanes `ex_ω(α^∨) = 0`, in particular at `ω₀`.
  Hence `c · I` is meromorphic with a domain of holomorphy containing `ω₀`, where it takes the
  value `c(ω₀) v`. Shift a small open subset of `W` by some `η ∘ H_Q` into the region
  `Re ex_ω(α^∨) < 0`; the shifted set lies in `C°`, and on its intersection with `U` and with the
  domain of holomorphy of `c`, a nonempty open set, the integrals of `I_Q` converge and
  `I_Q = c L = c I`. So `c(ω₀) v` is a value of `I_Q` at `ω₀`.

## Scope

The statement concerns the canonical family `ofMaximalSplitTorus` and values at a single point
`ω₀` off the hyperplanes `ex(α^∨) = 0`. It does not state that the Levi integral has a
continuation; nothing is proved here.
