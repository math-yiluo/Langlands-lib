import Langlands.Endoscopy.Weighted.FacetHeckeAdapted
import Langlands.Endoscopy.Weighted.FacetHeckeMotion
import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof

/-! # The incident alcove twisted by the first index -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v c₀ : ToralPoint D ℚ} {w : D.X ≃ₗ[ℤ] D.X}
  [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P}

/-- The absolute roots of the chart are closed under its Weyl subgroup. -/
theorem Chart.exists_root_of_mem_leviWeyl (C : Chart R P) (hw : w ∈ leviWeyl D R) :
    ∀ a : R, ∃ b : R, w (D.datum.root a) = D.datum.root b := by
  induction hw using Subgroup.closure_induction_right with
  | one => exact fun a => ⟨a, rfl⟩
  | mul_right w _ u hu ih | mul_inv_cancel w _ u hu ih =>
    obtain ⟨i, hi, rfl⟩ := hu
    intro a
    let j := C.L.index.symm ⟨i, hi⟩
    let l := C.L.index.symm a
    have href := InitialExpansion.root_reflectionPerm C.L j l
    simp only [j, l, Equiv.apply_symm_apply] at href
    change ∃ b : R, w (D.datum.reflection i (D.datum.root a)) = D.datum.root b
    rw [← href]
    exact ih _

/-- Transport the adapted direction by the inverse linear part and take a small
positive step from the source position in the resulting rational direction. -/
theorem Chart.Realizes.exists_twistedAlcove (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hv : t.Position v) (hc : t.Adapted v₀ c₀ q) (n : t.iwahoriWeyl v₀) :
    ∃ p, t.TwistedAlcove v₀ c₀ n v p := by
  obtain ⟨w, hw, ew⟩ := Transport.iwahoriWeyl_linearPart n⁻¹
  obtain ⟨l, hl, el⟩ := ht.exists_direction_sub hc.1.1 h₀
  have hw' := Transport.symm_mem_linearWeyl hw
  have hr (a : R) (ha : toralMotion w l (D.datum.root a) = 0) : a.val ∈ t.minimalRoots := by
    obtain ⟨b, hb⟩ := C.exists_root_of_mem_leviWeyl hw'.1 a
    rw [toralMotion_apply, hb, el b] at ha
    have hmin := hc.2.2.1 b ha
    refine ⟨a.property, fun z hz => ?_⟩
    have h := hmin.2 (toralMotion w.symm z) ((hw'.2 z).mpr hz)
    rw [← hb, toralMotion_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨s, hs, hp, hcl⟩ := ht.exists_incident hv ((hw.2 l).mpr hl) hr
  refine ⟨_, hp, hcl, fun a _ => ?_⟩
  obtain ⟨b, hb⟩ := C.exists_root_of_mem_leviWeyl hw'.1 a
  have hdiff : n.val.symm c₀ - n.val.symm v₀ = toralMotion w (c₀ - v₀) := ew _ _ hc.1.1 h₀
  rw [add_sub_cancel_left, LinearMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs,
    hdiff, toralMotion_apply, toralMotion_apply, hb, el b]

end Langlands.Endoscopy.Weighted.Facet
