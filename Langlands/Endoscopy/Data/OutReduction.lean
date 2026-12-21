import Langlands.Endoscopy.Data.Out

/-! # Reduction of the kernel of `Aut(G') → Out(G')` to a centralizer statement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

universe u

namespace EndoscopicDatum

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

/-- `Z(Ĝ) ∩ Aut(G')` lies in the kernel of `Aut(G') → Out(G')`. -/
theorem center_inf_aut_le_outKernel : center L.toMatrixLGroup ⊓ D.aut ≤ D.outKernel := by
  rintro z ⟨hz, hza⟩
  refine ⟨hza, 1, D.dual.one_mem, fun y hy => ?_⟩
  have hc : y * z = z * y := Subgroup.mem_centralizer_iff.mp hz.2 y (D.dual_le hy)
  rw [← hc]
  group

theorem dual_sup_le_outKernel : D.dual ⊔ (center L.toMatrixLGroup ⊓ D.aut) ≤ D.outKernel :=
  sup_le D.dual_le_outKernel D.center_inf_aut_le_outKernel

/-- The kernel of `Aut(G') → Out(G')` is `Ĝ' · (Z(Ĝ) ∩ Aut(G'))` as soon as every element of
`Ĝ` centralizing `Ĝ'` and multiplying `s̃` by a central element under conjugation lies in
`Ĝ' · Z(Ĝ)`. -/
theorem outKernel_eq_of_centralizer
    (h : ∀ c ∈ L.dual, (∀ y ∈ D.dual, c * y = y * c) →
      ∀ z ∈ center L.toMatrixLGroup, c * D.s * c⁻¹ = z * D.s →
      ∃ g ∈ D.dual, g⁻¹ * c ∈ center L.toMatrixLGroup) :
    D.outKernel = D.dual ⊔ (center L.toMatrixLGroup ⊓ D.aut) := by
  refine le_antisymm ?_ D.dual_sup_le_outKernel
  rintro x ⟨hx, k, hk, hxk⟩
  have hc : k⁻¹ * x ∈ D.aut := D.aut.mul_mem (D.aut.inv_mem (D.dual_le_aut hk)) hx
  obtain ⟨hcG, -, z, hz, hzs⟩ := hc
  have hcomm : ∀ y ∈ D.dual, k⁻¹ * x * y = y * (k⁻¹ * x) := by
    intro y hy
    have e := hxk y hy
    calc k⁻¹ * x * y = k⁻¹ * (x * y * x⁻¹) * x := by group
      _ = k⁻¹ * (k * y * k⁻¹) * x := by rw [e]
      _ = y * (k⁻¹ * x) := by group
  obtain ⟨g, hg, hgc⟩ := h _ hcG hcomm z hz hzs
  have hga : g⁻¹ * (k⁻¹ * x) ∈ D.aut :=
    D.aut.mul_mem (D.aut.inv_mem (D.dual_le_aut hg)) (D.aut.mul_mem
      (D.aut.inv_mem (D.dual_le_aut hk)) hx)
  have hx_eq : x = (k * g) * (g⁻¹ * (k⁻¹ * x)) := by group
  rw [hx_eq]
  exact Subgroup.mul_mem_sup (D.dual.mul_mem hk hg) ⟨hgc, hga⟩

end EndoscopicDatum

end Langlands.Endoscopy.Data
