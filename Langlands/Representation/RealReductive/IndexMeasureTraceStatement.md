# The trace of the index measure

Module `Langlands.Representation.RealReductive.IndexMeasureTraceStatement`, statement
`Langlands.RealReductive.IndexMeasureTraceStatement`. Nothing is proved here.

The measure `φ_E dk` on `K`, with `φ_E` the index density and `dk` the Haar measure of `K`
of total mass one, acts on an admissible representation by a finite-rank operator whose
trace is the Dolbeault index `I(V; E)`. This is the analogue for `𝔭⁻` of the
Euler–Poincaré principle for the measure of `Λ^• 𝔭`.

## Statement

`IndexMeasureTraceStatement R` holds for every linear real reductive group `R` with
`K = R.maximalCompact`; no hypothesis on `G` is made. Let

- `Hg : HermitianGrading R.harishChandraPair` be a Hermitian grading
  `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` (module `Langlands.Representation.Archimedean.HermitianGrading`);
- `E` be a finite-dimensional complex vector space with a representation `σK` of `K` and a
  Lie algebra map `σ : 𝔨_ℂ → End E` such that `R.IsKTypeDifferential σK σ` (continuous
  matrix coefficients, `σ` the differential of `σ_K`; module
  `Langlands.Representation.RealReductive.IndexDensity`);
- `V` be an admissible Hilbert representation of `G` (`IsAdmissibleLC V.action K`), with
  Harish-Chandra module `(ρ, dπ)` (`IsHarishChandraModuleOf R V.toFrechet ρ dπ`).

Then

- every Dolbeault cochain space `C^q(V; E) = Hg.dolbeaultCochains ρ dπ σK σ q` is a
  finite-dimensional complex vector space; and
- `HasTraceOn V.action R.maximalCompact R.maximalCompactHaar (R.indexDensity Hg σK) I`,
  where `I = Hg.dolbeaultIndex ρ dπ σK σ = ∑_{q ≤ dim 𝔭⁻} (−1)^q dim C^q(V; E)`
  (module `Langlands.Representation.Archimedean.DolbeaultComplex`). That is, the operator
  `v ↦ ∫_K φ_E(k) π(k) v dk` is trace class with trace `I(V; E)`.

The space `C^q(V; E)` consists of the alternating `q`-linear maps `𝔭⁻ → Hom(E, V_K)`
that are `K`- and `𝔨_ℂ`-equivariant, so `C^q(V; E) = Hom_{𝔨, K}(Λ^q 𝔭⁻ ⊗ E, V_K)`.

## Scope

No finite length is assumed: admissibility is enough, because only finitely many
`K`-types enter. The density `φ_E` is the one of `IndexDensityStatement`, read on `K`. The
Lie algebra map `σ` must be the differential of `σ_K`. The `𝔨_ℂ`-condition in the cochains
is imposed through `σ`, and with another `σ` it could remove cochains that the trace of
`φ_E dk` counts.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616, §2, p. 609: for the measure `ϕ_{P,γ}` on `K`, `π(conj ϕ_{P,γ}) =
  ∫_K π(k) conj χ_{P,γ}(k) dk` is of finite rank and its trace is
  `I(π; P, γ) = dim Hom_K(γ ⊗ S⁺, π) − dim Hom_K(γ ⊗ S⁻, π)`. The statement here is the same
  computation for the virtual representation `∑_i (−1)^i Λ^i 𝔭⁻ ⊗ E` of `K` in place of
  `γ ⊗ ([S⁺] − [S⁻])`. `S⁺` and `S⁻` are genuine representations of the spin double cover
  `K̃` of `K`; on the inverse image `T̃` of a maximal torus `T ⊂ K`, at `t̃ = exp_{K̃} H`,
  Labesse prints `tr S⁺ − tr S⁻ = ∏_{α ∈ P_n} (e^{α(H)/2} − e^{−α(H)/2})` (p. 609). The
  comparison here uses the half-spin labels fixed by this printed product. For the chamber
  `P_n` of the roots in `𝔭⁺`, with `ρ_n` half their sum and `e^{ρ_n}` the genuine character
  of `K̃` whose square is the pullback of `det(Ad | 𝔭⁺)`,
  `[S⁺] − [S⁻] = e^{ρ_n} ∑_i (−1)^i [Λ^i 𝔭⁻]` on `K̃`: these labels are the even and odd
  exterior degrees of the negative-root polarization `𝔭⁻`, twisted by `e^{ρ_n}`. With the
  genuine coefficient `γ = E ⊗ e^{−ρ_n}`, `γ ⊗ ([S⁺] − [S⁻])` descends to `K`, and
  `I(π; P_n, γ) = I(V; E)`, with no sign. If the exterior algebra of Labesse's adjacent
  display `S = Λ𝔭⁺ = S⁺ ⊕ S⁻` is read as `Λ` of the grading's `𝔭⁺` (twisted by `e^{−ρ_n}`),
  the labels swap in odd dimension and that index is `(−1)^{dim 𝔭⁻} I(V; E)`. The
  derivation is in the Markdown of `Langlands.Representation.RealReductive.IndexDensity`. Source ID
  `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- The statement is item S10.5‴ (X3) of the design note
  `notes/representation/real-reductive-groups-design.md`.

## Derivation

Put `τ_q = Λ^q 𝔭⁻ ⊗ E`, a finite-dimensional representation of `K` with character `χ_q`.

1. By the definition of `R.indexDensity`, `φ_E(k) = ∑_q (−1)^q χ_q(k⁻¹)` on `K`. Since
   `σ_K` is continuous, `τ_q` is a continuous representation of the compact group `K`, so
   `χ_q(k⁻¹) = conj χ_q(k)`.
2. For an irreducible representation `δ` of `K`, Schur orthogonality shows that
   `dim δ · ∫_K conj χ_δ(k) π(k) dk` is the projection of `V` onto its `δ`-isotypic
   component. By admissibility this component is finite-dimensional, and it consists of
   `K`-finite vectors. So `∫_K conj χ_δ(k) π(k) dk` has finite rank and trace
   `dim Hom_K(δ, V)`.
3. Decompose each `τ_q` into irreducibles (`K` is compact). By step 2 and linearity, the
   operator `∫_K φ_E(k) π(k) dk` has finite rank, so it is trace class, and its trace is
   `∑_q (−1)^q dim Hom_K(τ_q, V)`.
4. A `K`-equivariant map `τ_q → V` has image in the `K`-finite vectors, which are the
   space of the Harish-Chandra module. Since `σ` is the differential of `σ_K` and `dπ`
   restricted to `𝔨` is the differential of `ρ`, differentiating the `K`-equivariance
   along one-parameter subgroups of `K` gives the `𝔨_ℂ`-equivariance. So
   `C^q(V; E) = Hom_K(τ_q, V_K)`, finite-dimensional by step 2, and
   `dim C^q(V; E) = dim Hom_K(τ_q, V)`.
5. `τ_q = 0` for `q > dim 𝔭⁻`, so the alternating sums of steps 3 and 4 agree, and the
   trace is `I(V; E)`.

## Use

`IndexFunctionReductionStatement` takes this statement as a hypothesis. With it, a
function `f` given by `IndexFunctionExistenceStatement` has, on every admissible
representation of finite length, the same trace as `φ_E dk`, which is the trace hypothesis
of `RegularizedMeasureOrbitalStatement`. The derivation of
`IndexFunctionExistenceStatement` from `RegularizedMeasureExistenceStatement` also uses it:
it identifies the trace of `φ_E dk` with the index. When the shifted compact Casimir
`Ω_𝔨 − Z` (`Hg.casimirKPart`) acts on `E` by a scalar `c_E`, as it does for irreducible
`E` by Schur's lemma, the index vanishes on every irreducible representation on which the
Casimir element acts by a scalar other than `c_E` (`DolbeaultCasimirVanishingStatement`).
This single-value vanishing fails for reducible `E` in general: for `G = K = U(1)`, the
zero grading and `E` the sum of the characters of weights `0` and `1`, the index is `1` on
each of these two characters, whose Casimir values differ. For general `E`, the argument is
applied to each irreducible `K`-summand `E_j`, and the indices and the functions are summed:
`φ_E = ∑_j φ_{E_j}` and `I(V; E) = ∑_j I(V; E_j)`.
