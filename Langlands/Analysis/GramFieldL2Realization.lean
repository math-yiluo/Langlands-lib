import Langlands.Analysis.MeasurableCholesky
import Langlands.Analysis.InnerProductGraphExtension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

/-! # `L²` realization of a Hilbert space from a measurable field of Gram matrices

Let `μ` be a measure on `Z` and `z ↦ K z` a measurable field of positive semidefinite kernels on
`ℕ` with integrable diagonal. The rows `choleskyVector (K z) n` of the Cholesky factors are
square integrable fields with values in `ℓ²(ℕ)`; their classes `choleskyField μ K hK hint n` in
`L²(μ; ℓ²(ℕ))` have the inner products `∫ K z i j dμ` (`inner_choleskyField`).

If vectors `f n` of a Hilbert space `H` have these Gram integrals,
`⟪f i, f j⟫ = ∫ K z i j dμ`, there is a bounded operator `T : H → L²(μ; ℓ²(ℕ))` with
`T (f n) = choleskyField μ K hK hint n`, isometric on the closed span of the `f n` and zero on
its orthogonal complement (`exists_gramFieldRealization`).

Relations between the kernels pass to the realization. For a single kernel `K`, if
`K i' j = conj c * K i j` for all `j`, then the Cholesky row `i'` equals `c` times the row `i`
(`choleskyVector_eq_smul_of_kernel`). For a field, if `K z i' j = conj (c z) * K z i j` for all
`j` and `μ`-almost every `z`, then the representatives of `choleskyField μ K hK hint i'` and of
`z ↦ c z • choleskyField μ K hK hint i z` agree `μ`-almost everywhere
(`choleskyField_ae_eq_smul`).

Let `T : H →L[ℂ] L²(μ; E)` and `A : H →L[ℂ] H` be continuous linear maps and `c : Z → ℂ` an
almost everywhere strongly measurable, essentially bounded function. If `T (A v)` agrees
`μ`-almost everywhere with `z ↦ c z • (T v) z` for each vector `v` of a family, then the same
almost everywhere relation holds for every vector of the closed complex span of the family
(`ae_eq_smul_of_mem_closure_span`). In particular, an eigenvector `A x = t • x` in that closed
span satisfies `c z • (T x) z = t • (T x) z` for `μ`-almost every `z` (`ae_smul_eq_of_eigen`).
-/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Filter

set_option autoImplicit false

namespace Langlands.Analysis

/-- If row `i'` of a positive semidefinite kernel is `conj c` times row `i`, the Cholesky row
vector `i'` is `c` times the Cholesky row vector `i`. -/
theorem choleskyVector_eq_smul_of_kernel (K : PositiveKernel ℕ) {i i' : ℕ} {c : ℂ}
    (h : ∀ j, K i' j = conj c * K i j) :
    choleskyVector K i' = c • choleskyVector K i := by
  set u := choleskyVector K i' - c • choleskyVector K i with hu
  have h0 : ∀ j, ⟪u, choleskyVector K j⟫_ℂ = 0 := fun j => by
    rw [hu, inner_sub_left, inner_smul_left, inner_choleskyVector, inner_choleskyVector, h,
      sub_self]
  have hself : ⟪u, u⟫_ℂ = 0 := by
    nth_rewrite 2 [hu]
    rw [inner_sub_right, inner_smul_right, h0, h0, mul_zero, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hself)

/-- The squared norm of a Cholesky row vector is the real part of the diagonal entry. -/
theorem norm_choleskyVector_sq (K : PositiveKernel ℕ) (n : ℕ) :
    ‖choleskyVector K n‖ ^ 2 = (K n n).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_choleskyVector]
  rfl

section Field

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

/-- The Cholesky rows of a measurable field of positive semidefinite kernels with integrable
diagonal are square integrable. -/
theorem memLp_choleskyVector (K : Z → PositiveKernel ℕ)
    (hK : ∀ i j, Measurable fun z => K z i j) (hint : ∀ n, Integrable (fun z => K z n n) μ)
    (n : ℕ) : MemLp (fun z => choleskyVector (K z) n) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_choleskyVector (fun z => K z) hK n).aestronglyMeasurable).2 ?_
  simp only [norm_choleskyVector_sq]
  exact (hint n).re

/-- The class in `L²(μ; ℓ²(ℕ))` of the field of Cholesky rows of index `n`. -/
def choleskyField (K : Z → PositiveKernel ℕ) (hK : ∀ i j, Measurable fun z => K z i j)
    (hint : ∀ n, Integrable (fun z => K z n n) μ) (n : ℕ) : Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ :=
  (memLp_choleskyVector μ K hK hint n).toLp _

variable (K : Z → PositiveKernel ℕ) (hK : ∀ i j, Measurable fun z => K z i j)
  (hint : ∀ n, Integrable (fun z => K z n n) μ)

/-- The class `choleskyField μ K hK hint n` is represented by the field of Cholesky rows. -/
theorem choleskyField_ae_eq (n : ℕ) :
    choleskyField μ K hK hint n =ᵐ[μ] fun z => choleskyVector (K z) n :=
  MemLp.coeFn_toLp _

/-- The inner products of the Cholesky fields are the integrals of the kernels. -/
theorem inner_choleskyField (i j : ℕ) :
    ⟪choleskyField μ K hK hint i, choleskyField μ K hK hint j⟫_ℂ = ∫ z, K z i j ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [choleskyField_ae_eq μ K hK hint i, choleskyField_ae_eq μ K hK hint j]
    with z hi hj
  rw [hi, hj, inner_choleskyVector]

/-- Pointwise proportional kernel rows give proportional Cholesky fields. -/
theorem choleskyField_ae_eq_smul {i i' : ℕ} (c : Z → ℂ)
    (h : ∀ᵐ z ∂μ, ∀ j, K z i' j = conj (c z) * K z i j) :
    choleskyField μ K hK hint i' =ᵐ[μ] fun z => c z • choleskyField μ K hK hint i z := by
  filter_upwards [h, choleskyField_ae_eq μ K hK hint i', choleskyField_ae_eq μ K hK hint i]
    with z hz h1 h2
  rw [h1, h2, choleskyVector_eq_smul_of_kernel (K z) hz]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **`L²` realization.** Vectors whose inner products are the integrals of a measurable field of
positive semidefinite kernels are sent to the Cholesky fields by a bounded operator which is
isometric on their closed span and zero on its orthogonal complement. -/
theorem exists_gramFieldRealization (f : ℕ → H)
    (hgram : ∀ i j, ⟪f i, f j⟫_ℂ = ∫ z, K z i j ∂μ) :
    ∃ T : H →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ,
      (∀ n, T (f n) = choleskyField μ K hK hint n) ∧
      (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure, ‖T x‖ = ‖x‖) ∧
      (∀ x, (∀ n, ⟪f n, x⟫_ℂ = 0) → T x = 0) := by
  set V := Submodule.span ℂ (Set.range f) with hV
  set D := V.topologicalClosure with hD
  set S : Set (H × Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ) :=
    Set.range fun n => (f n, choleskyField μ K hK hint n) with hS
  have hSinner : ∀ s ∈ S, ∀ t ∈ S, ⟪s.2, t.2⟫_ℂ = ⟪s.1, t.1⟫_ℂ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (inner_choleskyField μ K hK hint i j).trans (hgram i j).symm
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_of_inner_eq S hSinner
  have hT₁f : ∀ n, T₁ (f n) = choleskyField μ K hK hint n := fun n => hT₁ _ ⟨n, rfl⟩
  -- `T₁` preserves norms on the span of the `f n`
  set L : H →ₗ[ℂ] H × Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ :=
    LinearMap.id.prod (T₁ : H →ₗ[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ) with hL
  have hLS : L '' Set.range f = S := by
    rw [← Set.range_comp, hS]
    congr 1
    funext n
    simp [hL, hT₁f]
  have hspan : Set.EqOn (fun x => ‖T₁ x‖) (fun x => ‖x‖) (V : Set H) := by
    intro x hx
    have hmem : L x ∈ Submodule.span ℂ S := by
      rw [← hLS, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hx
    have h := inner_snd_eq_inner_fst_of_mem_span hSinner hmem hmem
    change ⟪T₁ x, T₁ x⟫_ℂ = ⟪x, x⟫_ℂ at h
    simp only
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
  have hclos : ∀ x ∈ D, ‖T₁ x‖ = ‖x‖ := by
    intro x hx
    rw [← SetLike.mem_coe, hD, Submodule.topologicalClosure_coe] at hx
    exact hspan.closure (by fun_prop) continuous_norm hx
  have hfD : ∀ n, f n ∈ D := fun n =>
    Submodule.le_topologicalClosure V (Submodule.subset_span ⟨n, rfl⟩)
  refine ⟨T₁.comp D.starProjection, fun n => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 (hfD n), hT₁f]
  · rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hx, hclos x hx]
  · have hker : V ≤ LinearMap.ker (innerₛₗ ℂ x) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      simpa using inner_eq_zero_symm.1 (hx n)
    have hxD : x ∈ Dᗮ := by
      rw [hD, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
      intro u hu
      simpa using hker hu
    rw [ContinuousLinearMap.comp_apply, (Submodule.starProjection_apply_eq_zero_iff (K := D)).2 hxD,
      map_zero]

end Field

section Multiplier

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multiplication by an essentially bounded function, as an operator on `L²(μ; E)`. -/
def mulL2 (c : Lp ℂ ∞ μ) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL μ ∞ 2 2 c

/-- `mulL2 μ c` acts almost everywhere as pointwise multiplication by `c`. -/
theorem mulL2_ae_eq (c : Lp ℂ ∞ μ) (g : Lp E 2 μ) :
    mulL2 μ c g =ᵐ[μ] fun z => c z • g z := by
  rw [mulL2, ContinuousLinearMap.holderL_apply_apply]
  exact (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder c g

/-- **Transfer of multiplier relations.** Let `T : H →L[ℂ] Lp E 2 μ` and `A : H →L[ℂ] H` be
continuous linear maps and `c` an almost everywhere strongly measurable function with
`‖c z‖ ≤ C` almost everywhere. If `T (A (v i))` agrees `μ`-almost everywhere with
`z ↦ c z • T (v i) z` for each `i`, then `T (A x)` agrees `μ`-almost everywhere with
`z ↦ c z • T x z` for every `x` in the closed complex span of the `v i`. -/
theorem ae_eq_smul_of_mem_closure_span {ι : Type*} (T : H →L[ℂ] Lp E 2 μ) (A : H →L[ℂ] H)
    (v : ι → H) (c : Z → ℂ) (hc : AEStronglyMeasurable c μ) (C : ℝ)
    (hC : ∀ᵐ z ∂μ, ‖c z‖ ≤ C) (hv : ∀ i, T (A (v i)) =ᵐ[μ] fun z => c z • T (v i) z)
    {x : H} (hx : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    T (A x) =ᵐ[μ] fun z => c z • T x z := by
  have hcm := memLp_top_of_bound hc C hC
  set M := mulL2 (E := E) μ (hcm.toLp c) with hM
  have hMae : ∀ g : Lp E 2 μ, M g =ᵐ[μ] fun z => c z • g z := fun g => by
    filter_upwards [mulL2_ae_eq μ (hcm.toLp c) g, hcm.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hle : (Submodule.span ℂ (Set.range v)).topologicalClosure ≤
      LinearMap.ker ((T.comp A - M.comp T : H →L[ℂ] Lp E 2 μ) : H →ₗ[ℂ] Lp E 2 μ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (T.comp A - M.comp T).isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have heq : T (A (v i)) = M (T (v i)) :=
      Lp.ext ((hv i).trans (hMae (T (v i))).symm)
    simp [heq]
  have hx' : (T.comp A - M.comp T) x = 0 := LinearMap.mem_ker.1 (hle hx)
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, sub_eq_zero] at hx'
  rw [hx']
  exact hMae (T x)

/-- Under the hypotheses of `ae_eq_smul_of_mem_closure_span`, an eigenvector `A x = t • x` in
the closed complex span of the `v i` satisfies `c z • T x z = t • T x z` for `μ`-almost every
`z`. -/
theorem ae_smul_eq_of_eigen {ι : Type*} (T : H →L[ℂ] Lp E 2 μ) (A : H →L[ℂ] H) (v : ι → H)
    (c : Z → ℂ) (hc : AEStronglyMeasurable c μ) (C : ℝ) (hC : ∀ᵐ z ∂μ, ‖c z‖ ≤ C)
    (hv : ∀ i, T (A (v i)) =ᵐ[μ] fun z => c z • T (v i) z)
    {x : H} (hx : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) {t : ℂ}
    (hAx : A x = t • x) :
    ∀ᵐ z ∂μ, c z • T x z = t • T x z := by
  have h := ae_eq_smul_of_mem_closure_span μ T A v c hc C hC hv hx
  rw [hAx, map_smul] at h
  filter_upwards [h, Lp.coeFn_smul t (T x)] with z h1 h2
  rw [← h1, h2, Pi.smul_apply]

end Multiplier

end Langlands.Analysis
