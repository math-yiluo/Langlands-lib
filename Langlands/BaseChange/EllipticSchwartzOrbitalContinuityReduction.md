# Continuity of elliptic Schwartz orbital integrals from a uniform bound

Lean module: `Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction`, namespace
`Langlands.BaseChange`.

`EllipticSchwartzOrbitalContinuityReductionStatement.{u}` is the implication

`EllipticSchwartzOrbitalUniformBoundStatement.{u} → EllipticSchwartzOrbitalContinuityStatement.{u}`

between the propositions of the modules `Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundStatement`
and `Langlands.BaseChange.EllipticSchwartzOrbitalContinuityStatement`. The theorem
`ellipticSchwartzOrbitalContinuityReduction` proves it. The module proves neither proposition
outright.

Both propositions concern a nonarchimedean local field `F` of characteristic zero, `0 < n`,
`G = GL_n(F)` with center `Z`, and a Haar measure `μ` on `G ⧸ Z`. They use the weight
`Ξ = minorSphericalWeight F n` and the height `σ = matrixHeight F n`. The premise gives, at each
regular elliptic `γ`, a real `r`, an open `U ∋ γ` and a finite `B` with
`∫⁻ Ξ(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r) dμ ≤ B` for `x ∈ U`. The conclusion is the local
boundedness and continuity at `γ` of the orbital integrals of every `f` in the Harish-Chandra
Schwartz space.

## Mathematical origin

The implication is the step from the absolute convergence of orbital integrals of Schwartz
functions to their continuity in Laurent Clozel, *Invariant harmonic analysis on the Schwartz
space of a reductive p-adic group*, in Barker and Sally (eds.), *Harmonic Analysis on Reductive
Groups*, Progr. Math. 101, Birkhäuser (1991), §2, Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`.

- Lemma 1 and Theorem 2, printed p. 103: absolute convergence of `∫ Ξ (1 + ‖·‖)^{-N}` over an
  orbit gives absolute convergence and continuity of `O_γ` on `C(G)`.
- Proposition 2, printed p. 105: the germ expansion extends from compactly supported
  `K`-bi-invariant functions to `C_K(G)` by continuity.

Here the same idea is carried out uniformly near `γ`: a cut-off to `σ ≤ R` controls the tail.
The compactly supported part is handled by Harish-Chandra's compactness lemma, in the form
`exists_isCompact_conj_entry_le` of `Langlands.BaseChange.EllipticConjugationCompactness`, and by
dominated convergence.

## Auxiliary results

- `Langlands.Plancherel.LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant`: in a topological group, a function invariant under right
  multiplication by an open subgroup `L` is continuous. It is constant on the neighbourhood `g L`
  of each `g`.
- `exists_openSubgroup_entryNorm_le_one`: `GL_n(F)` has an open subgroup whose elements `k`
  satisfy `entryNorm k ≤ 1` and `entryNorm k⁻¹ ≤ 1`. The set of `k` with
  `|k_ij - δ_ij| < 1` and `|(k⁻¹)_ij - δ_ij| < 1` for all `i, j` is an open neighbourhood of `1`,
  by continuity of the absolute value (`Plancherel.continuous_residueNormalizedAbsoluteValue`).
  It contains a compact open subgroup by `LocalFieldTopology.generalLinear_compactOpen`. The
  ultrametric inequality gives integral entries.
- `matrixHeight_mul_of_entryNorm_le_one`: if `entryNorm k ≤ 1` and `entryNorm k⁻¹ ≤ 1`, then
  `σ(g k) = σ(g)`, by `entryNorm_mul_le` applied to `g k`, `g = (g k) k⁻¹`, `(g k)⁻¹ = k⁻¹ g⁻¹` and
  `g⁻¹ = k (g k)⁻¹`.

## Proof of `ellipticSchwartzOrbitalContinuityReduction`

Fix `F`, `n`, `μ`, `f` and `γ`, and take `r`, `U`, `B` from the premise.

1. **Schwartz estimates.** `GL_n(F)` has a compact open subgroup, so
   `HarishChandraSchwartz.mem_schwartzSubmodule_iff` places `f` in a level space: `f` is
   bi-invariant under a compact open subgroup `K` and every seminorm `ν_s(f)` is finite. By
   `HarishChandraSchwartz.norm_le_of_nu`, `|f(y)| ≤ ν_s(f) Ξ(y) (1 + σ(y))^{-s}` for all `s`
   and `y`. Right `K`-invariance makes `f` continuous.
2. **The orbital functions.** Put `o x q = f(q' x q'⁻¹)` with `q' = Quotient.out q`. By
   `QuotientGroup.mk_out_eq_mul`, the representative of `gZ` is `g z` with `z` central, and
   `(g z) x (g z)⁻¹ = g x g⁻¹`. This gives `o x (gZ) = f(g x g⁻¹)`. The composite of `o x` with
   `G → G ⧸ Z` is the continuous function `g ↦ f(g x g⁻¹)`, so `o x` is continuous for the
   quotient topology. It is therefore measurable for the Borel σ-algebra.
3. **Integrability and the uniform bound.** For `x ∈ U` the estimate with `s = r` gives
   `∫⁻ |o x| ≤ ν_r(f) B < ∞`. Hence `o x` is integrable and
   `∫ |o x| dμ ≤ (ν_r(f) B).toReal`, by `integral_norm_eq_lintegral_enorm`.
4. **Continuity at `γ`.** Let `ε > 0` and put `C₁ = ν_{r+1}(f)`. Choose `R ≥ 0` with
   `C₁ B / (1 + R) < ε / 3`. Let `h(y) = f(y)` if `σ(y) ≤ R` and `h(y) = 0` otherwise. By the
   auxiliary results, `f` and `σ` are both invariant under right multiplication by an open
   subgroup, so `h` is continuous. Put `oR x q = h(q' x q'⁻¹)`.
   - *Tail.* Where `σ(y) > R`, `|f(y)| ≤ C₁ Ξ(y)(1 + σ(y))^{-r} (1 + σ(y))^{-1}` and
     `(1 + σ(y))^{-1} ≤ (1 + R)^{-1}`. Hence, for `x ∈ U`,
     `|∫ (o x - oR x)| ≤ C₁ B / (1 + R) < ε / 3`, through `norm_integral_le_lintegral_norm`.
   - *Truncated part.* Choose a compact `C ⊆ U` of regular elliptic elements with `γ` in its
     interior. The regular elliptic set is open by `isOpen_regularElliptic`, and `G` is locally
     compact. If `σ(y) ≤ R`, the entries of `y` and `y⁻¹` are at most `e^R` in absolute value,
     because `max(entryNorm y, entryNorm y⁻¹) ≥ 1`. So `exists_isCompact_conj_entry_le` gives a
     compact `Q`, and `oR x q ≠ 0` with `x ∈ C` forces `q ∈ S`, the image of `Q` in `G ⧸ Z`. The
     set `S` is compact, and closed because `Z` is closed and `G ⧸ Z` is Hausdorff. On the compact
     set of `y` with entries of `y` and `y⁻¹` at most `e^R`
     (`isCompact_generalLinear_entry_le`), `|f| ≤ M_f`. Thus `|oR x| ≤ max(M_f, 0) 1_S` for
     `x ∈ C`, an integrable bound since `μ(S) < ∞`. For each `q`, `x ↦ oR x q` is continuous.
     Dominated convergence (`tendsto_integral_filter_of_dominated_convergence`, with the
     countably generated filter of neighbourhoods of `γ` in the second countable group `G`) gives
     `∫ oR x → ∫ oR γ`.
   - *Conclusion.* For `x ∈ U` with `|∫ oR x - ∫ oR γ| < ε / 3`, write `∫ o = ∫ oR + ∫ (o - oR)`
     (`integral_sub`). The triangle inequality bounds `|∫ o x - ∫ o γ|` by
     `ε / 3 + ε / 3 + ε / 3 = ε`.

The neighbourhood of the conclusion is the `U` of the premise, and its bound is
`(ν_r(f) B).toReal`.
