import Langlands.Analysis.GramFieldL2Realization

/-! # Gram-integral realizations of invariant subspaces

A bounded operator `T : H →L[ℂ] G` between complex inner product spaces is a *partial isometry
with initial space* `D` (`IsPartialIsometry D T`) if `‖T x‖ = ‖x‖` for `x ∈ D` and `T x = 0` for
`x ∈ Dᗮ`. When `D` admits an orthogonal projection, the kernel of such an operator is exactly
`Dᗮ` (`IsPartialIsometry.apply_eq_zero_iff`). Consequently, for such `D`:

* every map `R : H → H` preserving `Dᗮ` preserves the kernel of `T`
  (`IsPartialIsometry.apply_map_eq_zero`);
* a vector `y` with `⟪v, y⟫ ≠ 0` for some `v ∈ D` has `T y ≠ 0`
  (`IsPartialIsometry.apply_ne_zero`).

For any subspace `D`, a map `R` with a map `R'` such that `⟪R x, y⟫ = ⟪x, R' y⟫` for all `x, y`
and `R' D ⊆ D` preserves `Dᗮ` (`map_mem_orthogonal_of_adjoint`).

For operators with values in `L²(μ; E)`: let `D` admit an orthogonal projection and lie in the
closed complex span of a family `v i`, let `A, A₀ : H →L[ℂ] H` preserve `Dᗮ`, and let `c` be
almost everywhere strongly measurable and essentially bounded. If `T (A (v i))` agrees
`μ`-almost everywhere with `z ↦ c z • T (A₀ (v i)) z` for every `i`, the same holds with every
vector of `H` in place of `v i` (`IsPartialIsometry.ae_eq_smul_of_family`). A vector `x` with
`A₀ x = x` and `A x = t • x` then satisfies `c z • T x z = t • T x z` almost everywhere
(`IsPartialIsometry.ae_smul_eq_of_eigen`).

If a sequence `f n` of a Hilbert space has the Gram integrals `⟪f i, f j⟫ = ∫ K z i j dμ` of a
measurable field of positive semidefinite kernels with integrable diagonal, there is a partial
isometry with initial space the closed span of the `f n` sending `f n` to the Cholesky field of
index `n` (`exists_isPartialIsometry_choleskyField`). If moreover `A (f n) = f i`,
`A₀ (f n) = f i₀` and `K z i j = conj (c z) * K z i₀ j` for all `j` and almost every `z`, then
`T (A (f n))` agrees almost everywhere with `z ↦ c z • T (A₀ (f n)) z`
(`choleskyField_comp_ae_eq_smul`). `exists_invariantGramComponent` collects these properties of
one operator `T`.

`exists_mem_inner_ne_zero_of_le_closure_iSup`: a vector not orthogonal to a subspace `P`
contained in the closure of the sum of subspaces `Q c` is not orthogonal to some `Q c`.
-/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Filter

set_option autoImplicit false

namespace Langlands.Analysis

section Orthogonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `R` has an adjoint map `R'`, `⟪R x, y⟫ = ⟪x, R' y⟫`, and `R'` preserves `D`, then `R`
preserves `Dᗮ`. -/
theorem map_mem_orthogonal_of_adjoint {D : Submodule ℂ H} (R R' : H → H)
    (hadj : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R' y⟫_ℂ) (hR'D : ∀ y ∈ D, R' y ∈ D) {x : H}
    (hx : x ∈ Dᗮ) : R x ∈ Dᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← inner_conj_symm, hadj, Submodule.inner_left_of_mem_orthogonal (hR'D u hu) hx, map_zero]

/-- If a vector `y` is not orthogonal to a subspace `P` contained in the closure of the sum of
subspaces `Q c`, then `y` is not orthogonal to some `Q c`. -/
theorem exists_mem_inner_ne_zero_of_le_closure_iSup {ι : Type*} (Q : ι → Submodule ℂ H)
    {P : Submodule ℂ H} (hP : P ≤ (⨆ c, Q c).topologicalClosure) {y : H}
    (hy : ∃ v ∈ P, ⟪v, y⟫_ℂ ≠ 0) : ∃ c, ∃ v ∈ Q c, ⟪v, y⟫_ℂ ≠ 0 := by
  by_contra! hcon
  obtain ⟨v, hvP, hvy⟩ := hy
  have hle : (⨆ c, Q c).topologicalClosure ≤ (ℂ ∙ y)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    refine iSup_le fun c u hu => ?_
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).2 (hcon c u hu)
  exact hvy ((Submodule.mem_orthogonal_singleton_iff_inner_left).1 (hle (hP hvP)))

end Orthogonal

section ClosureSpan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Let `T : H →L[ℂ] Lp E 2 μ` and `A, A₀ : H →L[ℂ] H` be continuous linear maps and `c` an
almost everywhere strongly measurable function with `‖c z‖ ≤ C` almost everywhere. If
`T (A (v i))` agrees `μ`-almost everywhere with `z ↦ c z • T (A₀ (v i)) z` for every `i`, then
`T (A x)` agrees `μ`-almost everywhere with `z ↦ c z • T (A₀ x) z` for every `x` in the closed
complex span of the `v i`. -/
theorem ae_eq_smul_comp_of_mem_closure_span {ι : Type*}
    (T : H →L[ℂ] Lp E 2 μ) (A A₀ : H →L[ℂ] H) (v : ι → H) (c : Z → ℂ)
    (hc : AEStronglyMeasurable c μ) (C : ℝ) (hC : ∀ᵐ z ∂μ, ‖c z‖ ≤ C)
    (hv : ∀ i, T (A (v i)) =ᵐ[μ] fun z => c z • T (A₀ (v i)) z)
    {x : H} (hx : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    T (A x) =ᵐ[μ] fun z => c z • T (A₀ x) z := by
  have hcm := memLp_top_of_bound hc C hC
  set M := mulL2 (E := E) μ (hcm.toLp c) with hM
  have hMae : ∀ g : Lp E 2 μ, M g =ᵐ[μ] fun z => c z • g z := fun g => by
    filter_upwards [mulL2_ae_eq μ (hcm.toLp c) g, hcm.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hle : (Submodule.span ℂ (Set.range v)).topologicalClosure ≤
      LinearMap.ker ((T.comp A - M.comp (T.comp A₀) : H →L[ℂ] Lp E 2 μ) :
        H →ₗ[ℂ] Lp E 2 μ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (T.comp A - M.comp (T.comp A₀)).isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have heq : T (A (v i)) = M (T (A₀ (v i))) :=
      Lp.ext ((hv i).trans (hMae (T (A₀ (v i)))).symm)
    simp [heq]
  have hx' : (T.comp A - M.comp (T.comp A₀)) x = 0 := LinearMap.mem_ker.1 (hle hx)
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_eq_zero] at hx'
  rw [hx']
  exact hMae (T (A₀ x))

end ClosureSpan

section PartialIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A bounded operator `T` is a partial isometry with initial space `D` if it preserves norms on
`D` and vanishes on `Dᗮ`. -/
structure IsPartialIsometry (D : Submodule ℂ H) (T : H →L[ℂ] G) : Prop where
  /-- `T` preserves norms on `D`. -/
  norm_apply : ∀ x ∈ D, ‖T x‖ = ‖x‖
  /-- `T` vanishes on `Dᗮ`. -/
  apply_eq_zero : ∀ x ∈ Dᗮ, T x = 0

namespace IsPartialIsometry

variable {D : Submodule ℂ H} {T : H →L[ℂ] G}

/-- If `D` admits an orthogonal projection, the value of `T` at a vector is its value at the
orthogonal projection of the vector to `D`. -/
theorem apply_starProjection (hT : IsPartialIsometry D T) [D.HasOrthogonalProjection] (x : H) :
    T (D.starProjection x) = T x := by
  have h := hT.apply_eq_zero _ (D.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- If `D` admits an orthogonal projection, the kernel of a partial isometry with initial space
`D` is `Dᗮ`. -/
theorem apply_eq_zero_iff (hT : IsPartialIsometry D T) [D.HasOrthogonalProjection] {x : H} :
    T x = 0 ↔ x ∈ Dᗮ := by
  refine ⟨fun hx => ?_, hT.apply_eq_zero x⟩
  have h0 : ‖D.starProjection x‖ = 0 := by
    rw [← hT.norm_apply _ (D.starProjection_apply_mem x), hT.apply_starProjection, hx, norm_zero]
  exact (Submodule.starProjection_apply_eq_zero_iff (K := D)).1 (norm_eq_zero.1 h0)

/-- **Nonvanishing.** Let `D` admit an orthogonal projection. If `v ∈ D` and `⟪v, y⟫ ≠ 0`,
then `T y ≠ 0`. -/
theorem apply_ne_zero (hT : IsPartialIsometry D T) [D.HasOrthogonalProjection] {v y : H}
    (hv : v ∈ D) (hvy : ⟪v, y⟫_ℂ ≠ 0) : T y ≠ 0 := fun hy =>
  hvy (Submodule.inner_right_of_mem_orthogonal hv (hT.apply_eq_zero_iff.1 hy))

/-- **Kernel invariance.** Let `D` admit an orthogonal projection. A map `R : H → H` preserving
`Dᗮ` satisfies `T (R x) = 0` whenever `T x = 0`. -/
theorem apply_map_eq_zero (hT : IsPartialIsometry D T) [D.HasOrthogonalProjection] (R : H → H)
    (hR : ∀ x ∈ Dᗮ, R x ∈ Dᗮ) {x : H} (hx : T x = 0) : T (R x) = 0 :=
  hT.apply_eq_zero _ (hR x (hT.apply_eq_zero_iff.1 hx))

end IsPartialIsometry

end PartialIsometry

section Multiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Submodule ℂ H} {T : H →L[ℂ] Lp E 2 μ}

namespace IsPartialIsometry

/-- **Transfer of multiplier relations.** Let `D` admit an orthogonal projection and be
contained in the closed complex span of the `v i`, let `T : H →L[ℂ] Lp E 2 μ` be a partial
isometry with initial space `D`, and let `A, A₀ : H →L[ℂ] H` preserve `Dᗮ`. Let `c` be almost
everywhere strongly measurable with `‖c z‖ ≤ C` almost everywhere. If `T (A (v i))` agrees
`μ`-almost everywhere with `z ↦ c z • T (A₀ (v i)) z` for every `i`, then `T (A x)` agrees
`μ`-almost everywhere with `z ↦ c z • T (A₀ x) z` for every `x ∈ H`. -/
theorem ae_eq_smul_of_family (hT : IsPartialIsometry D T) [D.HasOrthogonalProjection]
    {ι : Type*} (v : ι → H) (hDv : D ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure)
    (A A₀ : H →L[ℂ] H) (hA : ∀ x ∈ Dᗮ, A x ∈ Dᗮ) (hA₀ : ∀ x ∈ Dᗮ, A₀ x ∈ Dᗮ) (c : Z → ℂ)
    (hc : AEStronglyMeasurable c μ) (C : ℝ) (hC : ∀ᵐ z ∂μ, ‖c z‖ ≤ C)
    (hv : ∀ i, T (A (v i)) =ᵐ[μ] fun z => c z • T (A₀ (v i)) z) (x : H) :
    T (A x) =ᵐ[μ] fun z => c z • T (A₀ x) z := by
  set xD := D.starProjection x with hxD
  have hperp : x - xD ∈ Dᗮ := D.sub_starProjection_mem_orthogonal x
  have hsplit : x = xD + (x - xD) := (add_sub_cancel xD x).symm
  have h1 : T (A x) = T (A xD) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, hT.apply_eq_zero _ (hA _ hperp), add_zero]
  have h2 : T (A₀ x) = T (A₀ xD) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, hT.apply_eq_zero _ (hA₀ _ hperp), add_zero]
  rw [h1, h2]
  exact ae_eq_smul_comp_of_mem_closure_span T A A₀ v c hc C hC hv
    (hDv (D.starProjection_apply_mem x))

/-- **Eigenvalue equations.** Under the hypotheses of `ae_eq_smul_of_family`, a vector `x` with
`A₀ x = x` and `A x = t • x` satisfies `c z • T x z = t • T x z` for almost every `z`. -/
theorem ae_smul_eq_of_eigen (hT : IsPartialIsometry D T) [D.HasOrthogonalProjection]
    {ι : Type*} (v : ι → H) (hDv : D ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure)
    (A A₀ : H →L[ℂ] H) (hA : ∀ x ∈ Dᗮ, A x ∈ Dᗮ) (hA₀ : ∀ x ∈ Dᗮ, A₀ x ∈ Dᗮ) (c : Z → ℂ)
    (hc : AEStronglyMeasurable c μ) (C : ℝ) (hC : ∀ᵐ z ∂μ, ‖c z‖ ≤ C)
    (hv : ∀ i, T (A (v i)) =ᵐ[μ] fun z => c z • T (A₀ (v i)) z) {x : H} (hA₀x : A₀ x = x)
    {t : ℂ} (hAx : A x = t • x) :
    ∀ᵐ z ∂μ, c z • T x z = t • T x z := by
  have h := hT.ae_eq_smul_of_family v hDv A A₀ hA hA₀ c hc C hC hv x
  rw [hAx, hA₀x, map_smul] at h
  filter_upwards [h, Lp.coeFn_smul t (T x)] with z h1 h2
  rw [← h1, h2, Pi.smul_apply]

end IsPartialIsometry

end Multiplier

section Realization

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
  (K : Z → PositiveKernel ℕ) (hK : ∀ i j, Measurable fun z => K z i j)
  (hint : ∀ n, Integrable (fun z => K z n n) μ)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Partial isometry onto the Cholesky fields.** If the Gram matrix of a sequence `f n` is
given by the integrals of a measurable field of positive semidefinite kernels with integrable
diagonal, there is a partial isometry with initial space the closed span of the `f n` sending
each `f n` to the Cholesky field of index `n`. -/
theorem exists_isPartialIsometry_choleskyField (f : ℕ → H)
    (hgram : ∀ i j, ⟪f i, f j⟫_ℂ = ∫ z, K z i j ∂μ) :
    ∃ T : H →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ,
      IsPartialIsometry (Submodule.span ℂ (Set.range f)).topologicalClosure T ∧
      ∀ n, T (f n) = choleskyField μ K hK hint n := by
  obtain ⟨T, hTf, hTiso, hTperp⟩ := exists_gramFieldRealization μ K hK hint f hgram
  refine ⟨T, ⟨hTiso, fun x hx => hTperp x fun n => ?_⟩, hTf⟩
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))) hx

/-- **Multiplier relations from kernel rows.** If `T (f n)` is the Cholesky field of index `n`,
`A (f n) = f i` and `A₀ (f n) = f i₀`, and the kernel rows satisfy
`K z i j = conj (c z) * K z i₀ j` for all `j` and almost every `z`, then `T (A (f n))` agrees
almost everywhere with `z ↦ c z • T (A₀ (f n)) z`. -/
theorem choleskyField_comp_ae_eq_smul {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (f : ℕ → G) (T : G → Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ)
    (hTf : ∀ n, T (f n) = choleskyField μ K hK hint n) (A A₀ : G → G) {n i i₀ : ℕ}
    (hA : A (f n) = f i) (hA₀ : A₀ (f n) = f i₀) (c : Z → ℂ)
    (hrow : ∀ᵐ z ∂μ, ∀ j, K z i j = conj (c z) * K z i₀ j) :
    T (A (f n)) =ᵐ[μ] fun z => c z • T (A₀ (f n)) z := by
  rw [hA, hA₀, hTf, hTf]
  exact choleskyField_ae_eq_smul μ K hK hint c hrow

/-- **Invariant Gram components.** Let the Gram matrix of a sequence `f n` of a Hilbert space be
given by the integrals of a measurable field of positive semidefinite kernels `K z` with
integrable diagonal, and let `D` be the closed span of the `f n`. There is a bounded operator
`T` to `L²(μ; ℓ²(ℕ))` such that
* `T (f n)` is the Cholesky field of index `n`;
* `T y ≠ 0` whenever `y` is not orthogonal to `D`;
* every map preserving `Dᗮ` preserves the kernel of `T`;
* if `A` and `A₀` preserve `Dᗮ`, `A (f n) = f (σ n)`, `A₀ (f n) = f (τ n)`, and the kernel rows
  satisfy `K z (σ n) j = conj (c z) * K z (τ n) j` for all `j` and almost every `z`, with `c`
  almost everywhere strongly measurable and essentially bounded, then every vector `x` with
  `A₀ x = x` and `A x = t • x` satisfies `c z • T x z = t • T x z` for almost every `z`. -/
theorem exists_invariantGramComponent (f : ℕ → H)
    (hgram : ∀ i j, ⟪f i, f j⟫_ℂ = ∫ z, K z i j ∂μ) :
    ∃ T : H →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ,
      (∀ n, T (f n) = choleskyField μ K hK hint n) ∧
      (∀ y, (∃ v ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure, ⟪v, y⟫_ℂ ≠ 0) →
        T y ≠ 0) ∧
      (∀ R : H → H, (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          R x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        ∀ x, T x = 0 → T (R x) = 0) ∧
      ∀ (A A₀ : H →L[ℂ] H) (σ τ : ℕ → ℕ) (c : Z → ℂ), AEStronglyMeasurable c μ →
        (∃ C : ℝ, ∀ᵐ z ∂μ, ‖c z‖ ≤ C) →
        (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          A x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          A₀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        (∀ n, A (f n) = f (σ n)) → (∀ n, A₀ (f n) = f (τ n)) →
        (∀ n, ∀ᵐ z ∂μ, ∀ j, K z (σ n) j = conj (c z) * K z (τ n) j) →
        ∀ (x : H) (t : ℂ), A₀ x = x → A x = t • x → ∀ᵐ z ∂μ, c z • T x z = t • T x z := by
  obtain ⟨T, hT, hTf⟩ := exists_isPartialIsometry_choleskyField μ K hK hint f hgram
  refine ⟨T, hTf, fun y ⟨v, hv, hvy⟩ => hT.apply_ne_zero hv hvy,
    fun R hR x hx => hT.apply_map_eq_zero R hR hx, ?_⟩
  intro A A₀ σ τ c hc ⟨C, hC⟩ hA hA₀ hσ hτ hrow x t hA₀x hAx
  exact hT.ae_smul_eq_of_eigen f le_rfl A A₀ hA hA₀ c hc C hC
    (fun n => choleskyField_comp_ae_eq_smul μ K hK hint f T hTf A A₀ (hσ n) (hτ n) c (hrow n))
    hA₀x hAx

end Realization

end Langlands.Analysis
