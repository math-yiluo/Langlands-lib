import Langlands.Endoscopy.Archimedean.SpectralRows

/-! # Expansion in the fibre of an infinitesimal character -/

namespace Langlands.Endoscopy.Archimedean.PW.Levi

theorem ParameterMap.finite_fibre {G H U V : Type*} [Group G] [Group H]
    [MulAction G U] [MulAction H V] [Finite G] (j : ParameterMap H G V U)
    (x : Orbits G U) : {y | j.orbit y = x}.Finite := by
  refine Quotient.inductionOn x fun u => ?_
  let lift : G → Orbits H V := fun g => Quotient.mk _ (j.identify.symm (g • u))
  apply (Set.finite_range lift).subset
  intro y
  refine Quotient.inductionOn y fun v hv => ?_
  change Quotient.mk (MulAction.orbitRel G U) (j.identify v) = Quotient.mk _ u at hv
  obtain ⟨g, hg⟩ := Quotient.exact hv
  refine ⟨g, ?_⟩
  simp [lift, hg]

namespace Characters

variable {L X : Type*}

theorem type_of_coeff (D : Characters X) (w : D.Dist) (ξ : D.LocalType)
    (hw : ∀ Z, D.act Z w = D.χ ξ Z • w)
    (i : D.Index) (hi : i ∈ (D.coord.basis.repr w).support) :
    D.ambient (D.coord.label i) = D.ambient ξ := by
  classical
  apply D.separates
  intro Z
  have hd : (D.coord.basis.coord i).comp (D.act Z) =
      D.χ (D.coord.label i) Z • D.coord.basis.coord i := by
    apply D.coord.basis.ext
    intro k
    rw [LinearMap.comp_apply, D.diagonal _ _ (D.coord.mem k), map_smul, LinearMap.smul_apply]
    by_cases hk : k = i
    · rw [hk]
    · simp [Module.Basis.coord_apply, hk]
  have he := LinearMap.congr_fun hd w
  rw [LinearMap.comp_apply, hw Z, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul, smul_eq_mul] at he
  exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) he.symm

variable (C : L → Characters X) {E : Type*} [AddCommGroup E] [Module ℂ E]
  (Φ : E →ₗ[ℂ] Families (data C))

theorem eigenSpan_eq (x : X) :
    eigenSpan C Φ x = Submodule.span ℂ
      ((fun y f => values (data C) (Φ f) y) '' {y | label (data C) (types C) y = x}) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, w, p, ξ, hx, hw, rfl⟩
    have eq : traceAt C Φ a w p =
        ∑ i ∈ ((C a).coord.basis.repr w).support,
          (C a).coord.basis.repr w i •
            (fun f => values (data C) (Φ f) ⟨a, i, p⟩) := by
      funext f
      unfold traceAt Blocks.Coordinates.extend
      erw [Module.Basis.constr_apply]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [eq]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨a, i, p⟩, ((C a).type_of_coeff w ξ hw i hi).trans hx, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, i, p⟩, hi, rfl⟩
    apply Submodule.subset_span
    refine ⟨a, (C a).coord.basis i, p, (C a).coord.label i, hi,
      (C a).diagonal _ _ ((C a).coord.mem i), ?_⟩
    funext f
    unfold traceAt Blocks.Coordinates.extend
    erw [Module.Basis.constr_basis]
    rfl

theorem mem_eigenSpan_iff (x : X) (F : E → ℂ) :
    F ∈ eigenSpan C Φ x ↔ ∃ k : Point (data C) →₀ ℂ,
      (∀ y ∈ k.support, label (data C) (types C) y = x) ∧
      ∀ f, F f = ∑ y ∈ k.support, k y * values (data C) (Φ f) y := by
  rw [eigenSpan_eq, Finsupp.mem_span_image_iff_linearCombination]
  apply exists_congr
  intro k
  rw [Finsupp.mem_supported, Finsupp.linearCombination_apply]
  refine and_congr Iff.rfl ?_
  rw [eq_comm, funext_iff]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Characters

open Characters

theorem spectralRows : SpectralRowsStatement := by
  classical
  intro G H U V _ _ _ _ _ j L C
  refine ⟨j.finite_fibre, fun Φ x F => mem_eigenSpan_iff C Φ x F, ?_, ?_⟩
  · intro w hw y
    exact (mem_eigenSpan_iff C LinearMap.id _ _).mp (hw y)
  · intro I D A B T d Φ Y ν Ψ hT
    choose k hk he using fun y => (mem_eigenSpan_iff C Φ _ _).mp (hT y)
    exact ⟨{ orbit := j.orbit, finite := j.finite_fibre, coeff := k,
             compatible := hk, evaluate := fun f y => he y f }, rfl⟩

end Langlands.Endoscopy.Archimedean.PW.Levi
