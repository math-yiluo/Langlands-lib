import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Mathlib.Analysis.Convex.Segment

/-! # Convexity of the positions fixed by a rational point -/

namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {p v q : ToralPoint D ℚ} {g : rationalPoints C.G}

local notation "Ω" => SeparableClosure F

private theorem affine_bound (hv : v ∈ segment ℚ p q) (d : ℚ) (χ : D.X)
    {z : WithTop ℝ} (hp : (((d + p χ : ℚ) : ℝ) : WithTop ℝ) ≤ z)
    (hq : (((d + q χ : ℚ) : ℝ) : WithTop ℝ) ≤ z) :
    (((d + v χ : ℚ) : ℝ) : WithTop ℝ) ≤ z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases le_total (p χ) (q χ) with h | h
  · refine le_trans (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr ?_)) hq
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h), congrArg (· * q χ) hab]
  · refine le_trans (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr ?_)) hp
    nlinarith [mul_nonneg hb (sub_nonneg.mpr h), congrArg (· * p χ) hab]

private theorem affine_splitBound (hv : v ∈ segment ℚ p q) (d : ℚ) (χ : D.X)
    {X : Additive (lieKernel C.G Ω)}
    (hp : C.splitBound p (d + p χ) X) (hq : C.splitBound q (d + q χ) X) :
    C.splitBound v (d + v χ) X := by
  refine ⟨fun χ₀ => affine_bound hv d χ (hp.1 χ₀) (hq.1 χ₀), fun a => ?_⟩
  have h (u : ToralPoint D ℚ) :
      rootDepth u (d + u χ) a = d + u (χ - D.datum.root a) := by
    rw [rootDepth, map_sub, add_sub_assoc]
  rw [h]
  exact affine_bound hv d _ (by rw [← h]; exact hp.2 a) (by rw [← h]; exact hq.2 a)

private theorem preserves_of_segment (hv : v ∈ segment ℚ p q)
    (hp : g ∈ C.fixer p) (hq : g ∈ C.fixer q)
    (d : ℚ) (X : Additive (lieKernel C.G Ω)) (hX : C.splitBound v d X) :
    C.splitBound v d (C.geometricAdjoint g X) := by
  have h {Y : Additive (lieKernel C.G Ω)} (s : ℚ) (χ : D.X)
      (hY : ∀ u : ToralPoint D ℚ, C.splitBound u (s + u χ) Y) :
      C.splitBound v (s + v χ) (C.geometricAdjoint g Y) :=
    affine_splitBound hv s χ (((C.fixes_iff p g).mp hp).2 _ _ |>.mpr (hY p))
      (((C.fixes_iff q g).mp hq).2 _ _ |>.mpr (hY q))
  let H := (C.expand.symm X).1
  let z := (C.expand.symm X).2
  have hx : X = C.expand (H, 0) + C.expand (0, z) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact (C.expand.apply_symm_apply X).symm
  have hz : C.expand (0, z) = ∑ a, z a • C.root a := C.roots z
  rw [hx, hz, map_add, map_sum]
  refine FixesRational.splitBound_add C v ?_
    (FixesRational.splitBound_sum C v _ fun a _ => ?_)
  · have ht : ∀ u : ToralPoint D ℚ, C.splitBound u (d + u 0) (C.expand (H, 0)) := by
      intro u
      rw [map_zero, add_zero]
      refine ⟨fun χ => ?_, fun a => ?_⟩
      · rw [LinearEquiv.symm_apply_apply]
        exact hX.1 χ
      · rw [LinearEquiv.symm_apply_apply]
        simp
    simpa only [map_zero, add_zero] using h d 0 ht
  · rw [map_smul]
    refine FixesRational.splitBound_smul C v (d := v (D.datum.root a)) _ (hX.2 a) ?_
    have hr : ∀ u : ToralPoint D ℚ, C.splitBound u (0 + u (D.datum.root a)) (C.root a) := by
      intro u
      rw [zero_add]
      exact (C.splitBound_root_iff u _ a).mpr le_rfl
    simpa only [zero_add] using h 0 _ hr

/-- A rational point fixing two toral points fixes their entire segment. -/
theorem fixer_inf_le_of_segment (C : Chart R P) (hv : v ∈ segment ℚ p q) :
    C.fixer p ⊓ C.fixer q ≤ C.fixer v := by
  rintro g ⟨hp, hq⟩
  refine (C.fixes_iff v g).mpr ⟨((C.fixes_iff p g).mp hp).1, fun d X =>
    ⟨fun h => ?_, preserves_of_segment hv hp hq d X⟩⟩
  have hi := preserves_of_segment hv ((C.fixer p).inv_mem hp) ((C.fixer q).inv_mem hq) d _ h
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hi

end Langlands.Endoscopy.Weighted.Facet.Chart
