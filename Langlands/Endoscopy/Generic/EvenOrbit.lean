import Langlands.Endoscopy.Generic.OrbitScaling
import Langlands.Endoscopy.Tempered.EvenTraceStatement

/-! # Adjoint orbits of the even special orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MulAction MeasureTheory EvenOrthogonal
open scoped _root_.Matrix

variable {F : Type} [Field F] (m : ℕ) (d : Fˣ)

/-- The determinant-one isometries in the coordinates of `EvenOrthogonal.lieSpace`. -/
def evenPoints : Subgroup (Matrix (Index m) (Index m) F)ˣ where
  carrier := {g | g.valᵀ * gram m d * g.val = gram m d ∧ g.val.det = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, Matrix.transpose_mul, mul_assoc, mul_assoc, ← mul_assoc _ g.val,
        ← mul_assoc g.valᵀ, ← mul_assoc g.valᵀ, hg.1, ← mul_assoc, hh.1]
    · rw [Units.val_mul, Matrix.det_mul, hg.2, hh.2, one_mul]
  inv_mem' {g} hg := by
    refine ⟨?_, ?_⟩
    · calc
        _ = (g⁻¹).valᵀ * (g.valᵀ * gram m d * g.val) * (g⁻¹).val := by rw [hg.1]
        _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, Units.mul_inv,
          Matrix.transpose_one, one_mul, mul_assoc, Units.mul_inv, mul_one]
    · have he := congrArg Matrix.det (Units.mul_inv g)
      rw [Matrix.det_mul, hg.2, one_mul, Matrix.det_one] at he
      exact he

/-- The adjoint action by conjugation on the rational Lie algebra. -/
@[instance_reducible] def evenAdjoint : MulAction (evenPoints m d) (lieSpace m d) where
  smul g X := ⟨g.val.val * X.val * (g.val⁻¹).val, by
    let J := gram m d
    have adj (a : evenPoints m d) : a.val.valᵀ * J = J * (a.val⁻¹).val := by
      have h : a.val.valᵀ * J * a.val.val = J := a.property.1
      calc
        _ = a.val.valᵀ * J * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [h]
    have hi : (g.val⁻¹).valᵀ * J = J * g.val.val := by
      have h := adj g⁻¹
      rw [Subgroup.coe_inv, inv_inv] at h
      exact h
    have hx : X.valᵀ * J = -(J * X.val) := eq_neg_of_add_eq_zero_left X.property
    change _ᵀ * J + J * _ = 0
    rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc, mul_assoc, adj,
      ← mul_assoc X.valᵀ J, hx, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, hi]
    simp only [mul_assoc, neg_add_cancel]⟩
  one_smul X := by
    apply Subtype.ext
    change (1 : Matrix (Index m) (Index m) F) * X.val * ((1 : (Matrix (Index m) (Index m) F)ˣ)⁻¹).val = X.val
    simp
  mul_smul g h X := by
    apply Subtype.ext
    change (g.val * h.val).val * X.val * ((g.val * h.val)⁻¹).val =
      g.val.val * (h.val.val * X.val * (h.val⁻¹).val) * (g.val⁻¹).val
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- Stabilizer volumes and square dilation in even orthogonal type. -/
def EvenOrbitStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    letI := evenAdjoint m d
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (x : lieSpace m d),
      let H := stabilizer G x
      (∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
        (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant) ∧
      (IsNilpotent x.val → OrbitModulus F G x (Module.finrank F (LinearMap.range
        ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace m d).subtype))))

end Langlands.Endoscopy.Generic
