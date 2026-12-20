import Langlands.Covering.KazhdanPatterson.KPTraceRealTriangularLift
import Langlands.Covering.KazhdanPatterson.KPTraceRealPolar

/-! # Polar decomposition in a real covering group -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson.RealTriangularLift
open Matrix KPArchRadial
open scoped unitInterval Matrix.Norms.Operator

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
local notation "GL" => (Langlands.GeneralLinear m ℝ)
local notation "M" => (Matrix (Fin m) (Fin m) ℝ)
local notation "P" => (Subtype (Matrix.PosDef (n := Fin m) (R := ℝ)))

private theorem positiveSegment_posDef (t : I) (H : P) :
    ((1 - (t : ℝ)) • (1 : M) + (t : ℝ) • H.val).PosDef := by
  rcases t.property.1.eq_or_lt with ht|ht
  · simp [← ht, PosDef.one]
  · exact PosDef.posSemidef_add (PosSemidef.one.smul (sub_nonneg.mpr t.property.2)) (H.property.smul ht)

private def positiveSegment : C(I × P, GL) where
  toFun x := (positiveSegment_posDef x.1 x.2).isUnit.unit
  continuous_toFun := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
    change Continuous (fun x : I × P => (1 - (x.1 : ℝ)) • (1 : M) + (x.1 : ℝ) • x.2.val)
    fun_prop

variable (D : RealTriangularLift m G) (hp : IsCoveringMap D.proj)

private theorem positiveSegment_zero (H : P) : positiveSegment (0, H) = D.proj 1 := by
  rw [map_one]
  apply Units.ext
  change (1 - ((0 : I) : ℝ)) • (1 : M) + ((0 : I) : ℝ) • H.val = 1
  simp

private def positivePath (hp : IsCoveringMap D.proj) : C(I × P, G) :=
  hp.liftHomotopy positiveSegment (.const _ 1) D.positiveSegment_zero

private theorem proj_positivePath (t : I) (H : P) :
    (D.proj (D.positivePath hp (t,H))).val = (1 - (t : ℝ)) • (1 : M) + (t : ℝ) • H.val := by
  have he := congrFun (hp.liftHomotopy_lifts positiveSegment (.const _ 1) D.positiveSegment_zero) (t,H)
  exact congrArg Units.val he

private theorem positivePath_zero (H : P) : D.positivePath hp (0,H) = 1 :=
  hp.liftHomotopy_zero positiveSegment (.const _ 1) D.positiveSegment_zero H

/-- Canonical lift of real positive definite matrices, starting at one. -/
def positiveLift (hp : IsCoveringMap D.proj) (H : P) : G := D.positivePath hp (1,H)

theorem continuous_positiveLift : Continuous (D.positiveLift hp) :=
  (D.positivePath hp).continuous.comp (continuous_const.prodMk continuous_id)

theorem proj_positiveLift (H : P) : (D.proj (D.positiveLift hp H)).val = H.val := by
  simp [positiveLift, proj_positivePath]

theorem positiveLift_one : D.positiveLift hp ⟨1, PosDef.one⟩ = 1 := by
  let f := fun t : I => D.positivePath hp (t, ⟨1, PosDef.one⟩)
  have he : f = fun _ => 1 := by
    refine hp.eq_of_comp_eq ((D.positivePath hp).continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 (D.positivePath_zero hp _)
    funext t
    apply Units.ext
    simp only [Function.comp_apply, f, proj_positivePath, map_one, Units.val_one, ← add_smul,
      sub_add_cancel, one_smul]
  exact congrFun he 1

variable [IsTopologicalGroup G]

/-- Any intertwiner of positive definite matrices also intertwines their canonical lifts. -/
theorem positiveLift_intertwine (X Y : P) (g : G)
    (h : X.val * (D.proj g).val = (D.proj g).val * Y.val) :
    D.positiveLift hp X * g = g * D.positiveLift hp Y := by
  have he : (fun t : I => D.positivePath hp (t,X) * g) =
      fun t => g * D.positivePath hp (t,Y) := by
    refine hp.eq_of_comp_eq (((D.positivePath hp).continuous.comp
      (continuous_id.prodMk continuous_const)).mul continuous_const)
      (continuous_const.mul ((D.positivePath hp).continuous.comp
        (continuous_id.prodMk continuous_const))) ?_ 0 ?_
    · funext t
      apply Units.ext
      simp only [Function.comp_apply, map_mul, Units.val_mul, proj_positivePath, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
    · simp only [positivePath_zero, one_mul, mul_one]
  exact congrFun he 1

/-- Positive factor of the projected matrix. -/
def stretch (g : G) : P := ⟨realPolarPositive (D.proj g).val, realPolarPositive_posDef (D.proj g).isUnit⟩

omit [IsTopologicalGroup G] in
theorem continuous_stretch : Continuous D.stretch :=
  (continuous_realPolarPositive.comp (Units.continuous_val.comp D.continuous_proj)).subtype_mk _

/-- The lifted orthogonal factor is the quotient by the canonical positive lift. -/
def polarLift (hp : IsCoveringMap D.proj) (g : G) : G := g * (D.positiveLift hp (D.stretch g))⁻¹

theorem continuous_polarLift : Continuous (D.polarLift hp) :=
  continuous_id.mul ((D.continuous_positiveLift hp).comp D.continuous_stretch).inv

omit [IsTopologicalGroup G] in
theorem proj_polarLift (g : G) : (D.proj (D.polarLift hp g)).val = realPolar (D.proj g).val := by
  rw [polarLift, map_mul, map_inv, Units.val_mul, Matrix.GeneralLinearGroup.coe_inv, proj_positiveLift]
  rfl

omit [IsTopologicalGroup G] in
theorem polarLift_one : D.polarLift hp 1 = 1 := by
  have he : D.stretch 1 = ⟨1, PosDef.one⟩ := by
    apply Subtype.ext
    have h := realPolar_mul_positive (D.proj 1).isUnit
    rw [map_one, Units.val_one, realPolar_posDef PosDef.one, one_mul] at h
    simpa only [stretch, map_one, Units.val_one] using h
  rw [polarLift, he, D.positiveLift_one, inv_one, mul_one]

omit [IsTopologicalGroup G] in
theorem polarLift_diagonal (t : Fin m → ℝ) : D.polarLift hp (D.lift (t,1)) = 1 := by
  let f := fun a : Fin m → ℝ => D.lift (a,1)
  have hf : Continuous f := D.continuous_lift.comp (continuous_id.prodMk continuous_const)
  have he : f = (D.positiveLift hp) ∘ D.stretch ∘ f := by
    refine hp.eq_of_comp_eq hf ((D.continuous_positiveLift hp).comp (D.continuous_stretch.comp hf))
      ?_ 0 ?_
    · funext a
      apply Units.ext
      simp only [Function.comp_apply, proj_positiveLift, stretch]
      have hd : (D.proj (f a)).val.PosDef := by
        rw [show f a = D.lift (a,1) from rfl, D.proj_lift]
        simp only [OneMemClass.coe_one, mul_one]
        exact posDef_diagonal_iff.mpr fun i => Real.exp_pos _
      simpa only [realPolar_posDef hd, one_mul] using (realPolar_mul_positive (D.proj (f a)).isUnit).symm
    · have h : D.positiveLift hp (D.stretch 1) = 1 := by
        simpa [polarLift] using D.polarLift_one hp
      simp [f, D.lift_one, h]
  exact mul_inv_eq_one.mpr (congrFun he t)

/-- Equivariance of the lifted polar decomposition under orthogonal multiplication. -/
theorem polarLift_orthogonal_mul (a g b : G)
    (ha : (D.proj a).valᵀ * (D.proj a).val = 1) (hb : (D.proj b).valᵀ * (D.proj b).val = 1) :
    D.polarLift hp (a * g * b) = a * D.polarLift hp g * b := by
  have hq : realPolar (D.proj (a * g * b)).val =
      (D.proj a).val * realPolar (D.proj g).val * (D.proj b).val := by
    have hb' : ((D.proj b).valᵀ)ᵀ * (D.proj b).valᵀ = 1 := by
      rw [transpose_transpose, mul_eq_one_comm.mpr hb]
    simpa only [transpose_transpose, map_mul, Units.val_mul] using
      realPolar_orthogonal_mul ha (D.proj g).isUnit hb'
  have h : (D.stretch g).val * (D.proj b).val = (D.proj b).val * (D.stretch (a * g * b)).val := by
    have hu := (D.proj (a * D.polarLift hp g)).isUnit
    rw [map_mul, Units.val_mul, D.proj_polarLift] at hu
    apply hu.mul_left_cancel
    change _ * (realPolarPositive (D.proj g).val * _) =
      _ * (_ * realPolarPositive (D.proj (a * g * b)).val)
    rw [← mul_assoc, mul_assoc (D.proj a).val, realPolar_mul_positive (D.proj g).isUnit,
      ← mul_assoc _ (D.proj b).val, ← hq, realPolar_mul_positive (D.proj (a * g * b)).isUnit,
      map_mul, map_mul, Units.val_mul, Units.val_mul]
  have he := D.positiveLift_intertwine hp _ _ b h
  rw [polarLift, polarLift, mul_inv_eq_iff_eq_mul, mul_assoc _ b _, ← he]
  group

end Langlands.KazhdanPatterson.RealTriangularLift
