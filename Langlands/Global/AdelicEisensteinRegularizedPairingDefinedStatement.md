# Regularized Levi integrals of two Eisenstein series are defined in general position

Module `Langlands.Global.AdelicEisensteinRegularizedPairingDefinedStatement`, namespace
`Langlands.Global`. It states one proposition, `EisensteinRegularizedPairingDefinedStatement`,
and proves nothing. Its imports, local instances and local notation are those of
`Langlands.Global.AdelicEisensteinRegularizedPairingVanishingStatement` (see its Markdown).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`).
  - §5.2, printed p.320: the integral `I(φ, ψ, T, ω)`, its meromorphic continuation in `ω` with
    singularities along the hyperplanes `⟨ω + λ + μ̄, ϖ^∨⟩ = 0` (`λ ∈ 𝓔_P(φ)`, `μ ∈ 𝓔_P(ψ)`
    exponents of `φ`, `ψ` along `P`, `μ̄` the complex conjugate of `μ`, `ϖ ∈ Δ̂_P`), and the
    regularized integral `∫^* φ ψ̄ = I(φ, ψ, T, 0)` when `I` is holomorphic near `ω = 0`.
  - §6, printed pp.321–322: Proposition 4 and the constant-term formulas (12)–(13). Together they
    show that every exponent of the constant term of `E_P(φ, λ)` along a standard parabolic
    subgroup `R` has the form `[w(λ + κ)]_R`, where `w` is a Bruhat representative for `R` and
    `P` (an element of `_RΩ_P`) and `κ ∈ 𝓔_{P_w}(φ)` is an exponent of `φ` along the parabolic
    `P_w ⊆ P` attached to `w`.
  - §6, printed p.322: Lemma 6. For `φ ∈ 𝒜²_P`, `w ∈ _QΩ_P`, `κ ∈ 𝓔_{P_w}(φ)` and
    `ϖ ∈ Δ̂_{Q_w}`, `Re⟨wκ, ϖ^∨⟩ ≤ 0`, with equality if and only if `ϖ^∨ ∈ w𝔞_P`.
  - §6, printed p.323: Corollary 2 and the proof of Proposition 5. The second step of that proof
    ("It therefore remains to show that `∫^* E_P(g, φ, λ) \overline{E_{P'}(g, φ', λ')} dg` is
    well-defined for `λ`, `λ'` in general position") is the content of this statement, for the
    Levi component `M_Q`.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, registered as `jacquet-lapid-rogawski-1999-periods`, cited by Lapid for the
  regularized integrals of §5.2. §12, printed p. 207, defines the regularized bilinear form
  `B_G`, gives the exponent condition for its definition, and states its invariance under
  `G(𝔸_f)` and its independence of `T`. Printed p. 208 defines the regularized integral over
  `P(F)\G(𝔸)¹` through the forms `B^1_{M_P}` on the Levi `M_P` and, for Eisenstein series,
  derives vanishing from the non-existence of an invariant pairing between the induced
  representations at generic parameters.

Provenance: derived. The proposition is the second step of Lapid's proof of Proposition 5,
transported to the Levi component `M_Q` of a standard parabolic subgroup `Q` and to the setting
of `EisensteinRegularizedPairingVanishingStatement`: relative Eisenstein series from
`Q_1, Q_2 ⊆ Q` to `Q`, integrated over `K`, at imaginary parameters, with the weighted Levi
integral and an explicit threshold for `T`.

## The statement

`EisensteinRegularizedPairingDefinedStatement` has the same binders and hypotheses as
`EisensteinRegularizedPairingVanishingStatement` (whose Markdown describes them in detail):

- the group data `F`, `G`, `i`, `ν`, `hG`, `hi`, the genericity of `ν`, the reflection data `D`,
  `hρ`, a subgroup `K` of `G(𝔸)` with the four conditions of
  `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, `rho`, `hsmooth`, `hcalc`;
- standard indices `SQ`, `S₁`, `S₂` with `S₁ ⊆ SQ`, `S₂ ⊆ SQ` and `S₁ ≠ SQ ∨ S₂ ≠ SQ`;
- forms `ψ_j ∈ 𝒜²_{Q_j}` (`IsSquareIntegrableInducedForm`);
- for every presentation `t_j` of `Q_j` inside `Q`, a function `E_j` and a set `D_j` of complex
  parameters of `Q_j`. Each `λ ↦ E_j(λ)(g)` is meromorphic in coordinates on `D_j`. In every
  real linear chart of the real parameters, the set of real points whose imaginary parameter
  lies in `D_j` is open and dense. On a sufficiently regular intrinsic chamber, `E_j(λ)` is the
  absolutely summable relative Eisenstein series `E^Q_{Q_j}(ψ_j, λ)`. At imaginary parameters
  in `D_j`, `E_j` is automorphic on `Q`. The whole-axis conclusion of
  `RelativeEisensteinImaginaryContinuationStatement` gives a sufficient instance of these
  hypotheses;
- linear coordinates `e_j : ℝ^{n_j} ≃ X^*(Q_j) ⊗ ℝ`, a pair `y = (y₁, y₂)` standing for
  `μ_j = i e_j(y_j)`, and the set `Y` of pairs with equal `𝔞_G`-components.

It asserts that there is a set `Z` of pairs such that `Y ∩ Z` is closed and
`Y ⊆ closure (Y ∖ Z)`, and for every compact set `C` of pairs there is `c₀` such that for every
`y ∈ C ∖ Z` with `μ_1 ∈ D_1` and `μ_2 ∈ D_2`, every Haar measure `μ_M` on `M_Q(𝔸)`, `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly
supported `β`, `x₁`, `x₂` with `E_j(μ_j)(a g) = a^{x_j} E_j(μ_j)(g)` for `a ∈ A_Q`, and every
`T ∈ 𝔞_0` with `c₀ < α(T)` for every simple relative root `α`, there is `v ∈ ℂ` with

`HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 μM T e β x₁ x₂ (E₁ μ_1) (E₂ μ_2) 0 v`:

the function `ω ↦ ∫_K I^{M_Q}(E_1(μ_1)(· k), E_2(μ_2)(· k), T, ω) dk` (in the weighted form
`leviTwistedTruncatedInnerProduct`) has a meromorphic continuation that is holomorphic at
`ω = 0`. The statement does not identify the value `v`.

## Relation to Lapid's proof

Lapid's second step shows that `I(φ, ψ, T, ω)` for `φ = E_P(φ, λ)`, `ψ = E_{P'}(φ', λ')` is
holomorphic at `ω = 0` for `(λ, λ')` in general position. By §5.2 the only possible
singularities are the hyperplanes `⟨ω + Λ + Λ̄', ϖ^∨⟩ = 0` for exponents `Λ`, `Λ'` of the two
constant terms along a standard parabolic subgroup `R` and `ϖ ∈ Δ̂_R`; the second exponent enters
through its complex conjugate. By Proposition 4 with (12)–(13), `Λ = [w(λ + κ)]_R` and
`Λ' = [w'(λ' + κ')]_R` with Bruhat representatives `w`, `w'` and `κ ∈ 𝓔_{P_w}(φ)`,
`κ' ∈ 𝓔_{P'_{w'}}(φ')`. (The display in the proof on printed p. 323 writes these exponents as
`(wλ + μ)_Q`, omitting the Weyl action on the inducing exponent; the expansion on p. 322
transports both summands, and the sign computation evaluates `wμ` and `w'μ'`.) At `ω = 0`,
`⟨Λ + Λ̄', ϖ^∨⟩ = ⟨wλ, ϖ^∨⟩ + ⟨\overline{w'λ'}, ϖ^∨⟩ + ⟨wκ + \overline{w'κ'}, ϖ^∨⟩` is a
non-constant real-affine function of `(λ, λ')` unless `ϖ^∨ ∈ w𝔞_0^P ∩ w'𝔞_0^{P'}`. In that
case its real part is `Re⟨wκ, ϖ^∨⟩ + Re⟨w'κ', ϖ^∨⟩ < 0` by Lemma 6, applied to the same
transported exponents `wκ` and `w'κ'` that occur in the labels; so the pole equation has no
solution. For imaginary `λ, λ'` the conjugation turns `wλ + \overline{w'λ'}` into the
difference `wλ - w'λ'`.

For `M_Q` the same argument applies for each `k ∈ K` to the Eisenstein series on `M_Q` induced
from `Q_j ∩ M_Q`. The intrinsic inducing slice of `ψ_j` at `k` is
`m ↦ δ_Q(m)^{-1/2} ψ_j(m k)` (`normalizedLeviValue`), and the relative series at `m k` is
`δ_Q(m)^{1/2}` times the Levi Eisenstein series of that slice; the factor is one on
`M_Q(𝔸)¹`. Since `ψ_j` is `K`-finite, these slices lie in a finite-dimensional space, and a
fixed finite basis of it (as in `nestedLeviInducingProfiles`) gives a finite collection of
pole conditions. The exceptional set `Z` collects the hyperplanes so obtained, and the threshold
`c₀` comes from the continuation of the Levi integrals for `T` beyond a threshold together with
the boundedness of the exponents on compact sets of parameters (Corollary 2). The reasons for the
general-position set `Z` (closed with empty interior in `Y`), the quantification over the central
exponents `x_j` and the threshold per compact set are explained in the Markdown of
`EisensteinRegularizedPairingVanishingStatement`.

Together with `EisensteinRegularizedPairingValueVanishingStatement`, the first step of Lapid's
proof, this statement gives `EisensteinRegularizedPairingVanishingStatement`; the theorem
`eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing` in
`Langlands.Global.AdelicEisensteinRegularizedPairingVanishingReduction` carries this out.

## Scope

Nothing is proved here. The statement asserts only the existence of a value of the continuation
at `ω = 0`, at imaginary parameters with `(μ_1, μ_2) ∉ Z`, `μ_1 ∈ D_1`, `μ_2 ∈ D_2`, and for `T`
beyond the threshold.
