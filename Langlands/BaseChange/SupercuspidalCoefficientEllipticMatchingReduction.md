# Elliptic matching of supercuspidal coefficients from three analytic statements: proof

The module `Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction` proves
`supercuspidalCoefficientEllipticMatchingReduction :
SupercuspidalCoefficientEllipticMatchingReductionStatement.{u, v, uV, uW}`: the cusp-form
statement `SupercuspidalWindowCoefficientCuspFormStatement`, the Schur orthogonality statement
`SupercuspidalWindowSchurOrthogonalityStatement` and the orbital statement
`SupercuspidalCoefficientEllipticOrbitalStatement`, each at `{u, v, uW}` (for `E`) and at
`{u, u, uV}` (for `F` over itself), imply
`SupercuspidalCoefficientEllipticMatchingStatement.{u, v, uV, uW}`.

## Helper lemmas

- `isLocallyConstant_smoothDual_coefficient`: `x ↦ λ(τ(x)⁻¹ v)` is locally constant for a smooth
  form `λ`, since it is right invariant under the open stabilizer of `λ` (Mathlib's
  `Representation.dual_apply`).
- `exists_compact_openSubgroup_le` (from the Library's van Dantzig theorem
  `Langlands.Topology.LocallyProfiniteProof.vanDantzig`) and
  `exists_smoothDual_apply_ne_zero`: an irreducible smooth representation of a locally
  profinite group has a smooth form `λ` and a vector `u` with `λ(u) ≠ 0` (irreducibility gives
  `W ≠ 0`; the Library's `exists_smoothDual_pairing_ne_zero_of_ne_zero` separates vectors).
- `twistedDistribution_eq_of_integratedAction`: if `ρ(φ) u = d λ(u) w` for all `u`, then
  `tr(ρ(φ) ∘ B) = d λ(B w)`, because `ρ(φ) ∘ B` is the rank-one operator
  `FiniteRankEnd.rankOne (d • λ ∘ B) w` (`FiniteRankEnd.trace_rankOne`).
- `isNormAssociated_one`: for `σ = 1` and `l = 1`, `γ` is associated with itself.
  The Library's `isCyclicAlgebra_one` (module `Langlands.BaseChange.Norm`) and
  `sigmaIntertwinerOne` (module `Langlands.BaseChange.PseudoCoefficientExistenceReduction`,
  the identity as an isomorphism of `π` onto `π^1`) give the rest of the data for applying the
  orbital statement to `F` over itself.

## The proof

Let the data of the target be given: `F`, the cyclic `E` of degree `l`, `σ`, `0 < n`, `τ` with
the σ-intertwiner `A`, `π`, `c ≠ 0` with the character hypothesis, and Haar measures `μF`,
`μE`. The modules' notation: `b_m = determinantWindow F m`.

1. *Test functions.* Choose `λ, u₀` with `λ(u₀) ≠ 0` and `λ', w` with `λ'(w) ≠ 0`
   (`exists_smoothDual_apply_ne_zero`), and put `v = A⁻¹ u₀`. The cusp-form statement gives
   `φ = b_{nl} · λ(τ(·)⁻¹ v)` on `GL_n(E)` with vanishing constant terms and
   `f₁ = b_{n·1} · λ'(π(·)⁻¹ w)` on `GL_n(F)`.
2. *Traces.* Schur orthogonality gives `dE, dF ≠ 0` with `τ(φ) u = dE λ(u) v` and
   `π(f₁) u = dF λ'(u) w` (the window length `n [E : F]` is `n l` by `IsCyclicAlgebra`). Hence
   `T_E = tr(τ(φ) ∘ A) = dE λ(u₀) ≠ 0` and `T_F = tr(π(f₁) ∘ 1) = dF λ'(w) ≠ 0`; the first is the
   last clause of the target.
3. *The test function on `GL_n(F)`.* Let `H = N_{E/F}(E^×) ⊆ F^×`, open by
   `IsCyclicAlgebra.normRange_isOpen_finiteIndex` and hence closed, `κ = c T_E / T_F`, and
   `ψ = κ · 1_H`, locally constant on `F^×`. The cusp-form statement gives
   `f = b_{nl} · ψ(det) · λ'(π(·)⁻¹ w)` with vanishing constant terms. At a regular elliptic
   `γ` that is not a norm, `det γ ∉ H` by `ellipticNormCriterion`, so `f(γ) = 0`.
4. *Concordance.* Let `(δ, γ)` be associated with `γ` regular elliptic, `μδ`, `μγ` associated
   right Haar measures and `νδ`, `νγ` compatible quotient measures, and let `a` be given by the
   hypothesis: `Θ_π(γ⁻¹) = a` and `Θ^{A⁻¹}_τ(δ⁻¹) = c a`.
   - The orbital statement for `E` gives compact support of
     `x ↦ b_{nl}(x) c_E(x⁻¹ δ x^σ)`, `c_E = λ(τ(·)⁻¹ v)`, and its integral `c a T_E`.
     `mul_twistedOrbitalIntegral_eq` with the twist `entrywiseAut σ n` (continuous,
     `continuous_entrywiseAut_of_isModuleTopology`), the element
     `baseChange (scalar ϖ)` of the σ-centralizer (order `n l`) and `β = b_{nl}` gives
     `C_δ · Λ_σ(φ, δ) = b_{nl}(δ) · c a T_E`, with `C_δ = ∫ b_{nl} dμδ`.
   - The orbital statement for `F` over itself, with `σ = 1`, `l = 1`, the identity
     intertwiner, `isNormAssociated_one` and the value `a` (`hasTwistedCharacterValue_one_iff`),
     gives compact support and integral `a T_F` for `x ↦ b_n(x) c_F(x⁻¹ γ x)`. With the twist
     `MonoidHom.id`, the scalar `ϖ` of order `n` and `β = b_{nl} · ψ ∘ det` (invariant under
     conjugation), `mul_twistedOrbitalIntegral_eq` gives
     `C_γ · Λ(f, γ) = b_{nl}(γ) ψ(det γ) · a T_F`, with `C_γ = ∫ b_n dμγ`.
   - `integral_determinantWindow_associated` gives `C_δ = C_γ`;
     `IsNormAssociated.norm_determinant_eq` gives `N_{E/F}(det δ) = det γ`, hence
     `b_{nl}(δ) = b_{nl}(γ)` and, since `γ` is a norm, `ψ(det γ) = κ`
     (`ellipticNormCriterion`).
   - `C_δ ≠ 0` by `integral_determinantWindow_subgroup_ne_zero`, applied to the compactly
     supported function `x ↦ b_{nl}(x) λ(τ(x⁻¹ δ x^σ)⁻¹ τ(δ) u₀)` of the orbital statement for
     the coefficient of `τ(δ) u₀`: on the σ-centralizer it equals `b_{nl}(t) λ(u₀)`.
   Cancelling `C_δ` in `C_δ Λ_σ(φ, δ) = b c a T_E = b κ a T_F = C_γ Λ(f, γ)` gives
   `Λ_σ(φ, δ) = Λ(f, γ)`.

## Sources

This is the Library's assembly of steps 4–5 of the proof sketch in
`Langlands/BaseChange/SupercuspidalCoefficientEllipticMatchingStatement.md`; the analytic
inputs are the three premise statements. Concordance and associated measures are those of
Henniart–Lemaire 2011, I.2.5 (printed pp. 17–18), and the norm criterion is Arthur–Clozel 1989,
Chapter 1, Lemma 1.4 (printed pp. 8–9; in the Library `ellipticNormCriterion`).
