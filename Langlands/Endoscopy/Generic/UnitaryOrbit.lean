import Langlands.Endoscopy.Generic.OrbitScaling
import Langlands.Endoscopy.Tempered.UnitaryTraceStatement
import Langlands.Endoscopy.Classical.UnitaryParabolic
import Langlands.LocalField.FiniteExtension

/-! # Adjoint orbits of the quasi-split unitary group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MulAction MeasureTheory UnitaryRegular QuasiSplitUnitary Tempered.TraceCartan Shimura.KottwitzDual
open scoped _root_.Matrix

variable {F : Type} [Field F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)

theorem unitary_mem (g : GeneralLinear n (Extension a)) :
    g ∈ groupOf (conjugation a) n ↔
      g.valᴴ * signedAntidiagonal n (Extension a) * g.val = signedAntidiagonal n (Extension a) := by
  have h : conjugation a * conjugation a = 1 := by
    ext x : 1
    exact star_star x
  exact mem_groupOf_iff_conjTranspose (conjugation a) h g

/-- Conjugation on the rational unitary Lie algebra. -/
@[instance_reducible] def unitaryAdjoint :
    MulAction (groupOf (conjugation a) n) (lieSpace a n) where
  smul g X := ⟨g.val.val * X.val * (g.val⁻¹).val, by
    let J := signedAntidiagonal n (Extension a)
    have adj (u : groupOf (conjugation a) n) : u.val.valᴴ * J = J * (u.val⁻¹).val := by
      have h : u.val.valᴴ * J * u.val.val = J := (unitary_mem a n _).mp u.property
      calc
        _ = u.val.valᴴ * J * u.val.val * (u.val⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [h]
    have hi : (g.val⁻¹).valᴴ * J = J * g.val.val := by
      have h := adj g⁻¹
      rw [Subgroup.coe_inv, inv_inv] at h
      exact h
    have hx : X.valᴴ * J = -(J * X.val) := eq_neg_of_add_eq_zero_left X.property
    change (g.val.val * X.val * (g.val⁻¹).val)ᴴ * J + J * _ = 0
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, mul_assoc, mul_assoc, adj,
      ← mul_assoc X.valᴴ J, hx, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, hi]
    simp only [mul_assoc, neg_add_cancel]⟩
  one_smul X := by
    apply Subtype.ext
    change (1 : Matrix (Fin n) (Fin n) (Extension a)) * X.val * ((1 : GeneralLinear n (Extension a))⁻¹).val = X.val
    simp
  mul_smul g h X := by
    apply Subtype.ext
    change (g.val * h.val).val * X.val * ((g.val * h.val)⁻¹).val =
      g.val.val * (h.val.val * X.val * (h.val⁻¹).val) * (g.val⁻¹).val
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- Unimodularity for all unitary stabilizers and the square dilation
modulus for every nilpotent in the rational Lie algebra. -/
def UnitaryOrbitStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) n
    letI := unitaryAdjoint a n
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (x : lieSpace a n),
      let H := stabilizer G x
      (∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
        (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant) ∧
      (IsNilpotent x.val → OrbitModulus F G x (Module.finrank F (LinearMap.range
        ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace a n).subtype))))

end Langlands.Endoscopy.Generic
