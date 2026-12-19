import Langlands.Endoscopy.Weighted.LabelMass

/-! # Conjugating the inertia maps of a label -/

noncomputable section
open scoped TensorProduct NNReal
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

section
variable {D : BasedDatum} {S : Set D.I} {k : Type*} [Field k]
  {l : ToralLabel D (AlgebraicClosure k)}

private theorem conjugate_label (w b : D.X ≃ₗ[ℤ] D.X) (τ : TameOperator k) :
    changeLabel (w * b * w⁻¹) τ.onGrade (weylLabel w l) =
    weylLabel w (changeLabel b τ.onGrade l) := by
  have h (u : D.X ≃ₗ[ℤ] D.X) :
      changeLabel u τ.onGrade (weylLabel w l) = changeLabel (u * w) τ.onGrade l := by
    simp only [changeLabel, weylLabel, List.map_map]
    rfl
  rw [h, mul_assoc, inv_mul_cancel, mul_one]
  simp only [changeLabel, weylLabel, List.map_map]
  rfl

private theorem conjugate_inertia (w : leviWeyl D S) (a : Module.End ℤ D.X)
    (ha : a ∈ labelInertia S l) :
    ∃ b ∈ labelInertia S (weylLabel w.val l),
      b.comp w.val.toLinearMap = w.val.toLinearMap.comp a := by
  obtain ⟨τ, v, hγ, hv, rfl⟩ := ha
  refine ⟨_, ⟨τ, w * v * w⁻¹, hγ, ?_, rfl⟩, ?_⟩
  · change changeLabel (w.val * v.val * w.val⁻¹) τ.onGrade (weylLabel w.val l) = _
    rw [conjugate_label, hv]
  · ext x
    change w.val (v.val (w.val.symm (w.val x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

private theorem pull_fixed (w : leviWeyl D S) (x : ℚ ⊗[ℤ] D.X)
    (hx : w.val.baseChange ℤ ℚ _ _ x ∈ labelInertiaFixed S (weylLabel w.val l)) :
    x ∈ labelInertiaFixed S l := by
  let W := w.val.baseChange ℤ ℚ _ _
  simp only [labelInertiaFixed, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_apply] at hx ⊢
  intro a
  obtain ⟨b, hb, he⟩ := conjugate_inertia w a.val a.property
  have hrat := congrArg (LinearMap.baseChange ℚ) he
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hrat
  apply W.injective
  exact (DFunLike.congr_fun hrat x).symm.trans (hx ⟨b, hb⟩)

private theorem map_fixed (w : leviWeyl D S) :
    (labelInertiaFixed S l).map (w.val.baseChange ℤ ℚ _ _).toLinearMap =
      labelInertiaFixed S (weylLabel w.val l) := by
  let W := w.val.baseChange ℤ ℚ _ _
  ext x
  obtain ⟨x, rfl⟩ := W.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  refine ⟨?_, pull_fixed w x⟩
  intro hx
  apply pull_fixed w⁻¹
  change W.symm (W x) ∈ labelInertiaFixed S (weylLabel w.val⁻¹ (weylLabel w.val l))
  rwa [LinearEquiv.symm_apply_apply, ← weylLabel_mul, inv_mul_cancel, weylLabel_one]

end

theorem labelMassInvariant {D : BasedDatum} (S : Set D.I) {k : Type*} [Field k] [Finite k]
    (l : ToralLabel D (AlgebraicClosure k)) : LabelMassStatement S l := by
  refine ⟨fun w => ⟨conjugate_inertia w, map_fixed w⟩, ?_⟩
  unfold labelOrbitMass
  obtain ⟨w, hw, he⟩ := labelOrbit_eq_iff.mp (labelOrbit_surjective S (labelOrbit S l)).choose_spec
  have hmap := map_fixed (l := (labelOrbit_surjective S (labelOrbit S l)).choose)
    (⟨w, hw⟩ : leviWeyl D S)
  have hr := ((w.baseChange ℤ ℚ _ _).ofSubmodules _ _ hmap).finrank_eq
  rw [labelMass, labelMass, hr, he]

end Langlands.Endoscopy.Weighted
