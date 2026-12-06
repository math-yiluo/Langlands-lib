import Langlands.Shimura.Unitary.HarrisBallLinearDerivative

/-! # The weighted polynomial action of the norm-one matrix group -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d

/-- The distinguished-factor projection on the compact subgroup. -/
abbrev ballUnitaryCompactMatrix : K →* A := (ballUnitaryMatrix r d).comp (Subgroup.subtype K)

theorem ballUnitaryCompactMatrix_mem (k : K) :
    ballUnitaryCompactMatrix k ∈ ballStabilizerSet r := by
  refine ⟨harrisUnitaryMatrix_preserves_signature k.val, ?_⟩
  have fixes (g : G) (hg : g ∈ K) : g • harrisBallOrigin r = harrisBallOrigin r := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff] at hg
    exact hg
  exact congrArg Subtype.val (fixes k.val k.property)

/-- A form-preserving matrix lifts to the norm-one group with identity components away
from the distinguished place. -/
def ballUnitaryLift (a : A) (ha : star a * J * a = J) : G := by
  have hleft : (J * star a * J) * a = 1 := by
    calc (J * star a * J) * a = J * (star a * J * a) := by simp only [mul_assoc]
      _ = 1 := by rw [ha, signatureMatrix_sq]
  have hdet := Matrix.isUnit_det_of_left_inverse hleft
  let u := ((Matrix.isUnit_iff_isUnit_det a).mpr hdet).unit
  let x : (I → A)ˣ := MulEquiv.piUnits.symm fun i => if i = d then u else 1
  refine ⟨x, ((harrisArchimedeanInvolution (r + 1) I d).mem_unitary_iff x).mpr ?_⟩
  funext i
  change ((x : I → A) i) * signatureAdjoint (r + 1) (if i = d then r + 1 - 1 else r + 1)
    ((x : I → A) i) = 1
  by_cases hi : i = d
  · have hx : (x : I → A) i = a := by
      change ((if i = d then u else 1 : Aˣ) : A) = a
      rw [ite_eq_left hi]
      exact IsUnit.unit_spec _
    rw [hx, ite_eq_left hi, Nat.add_sub_cancel]
    change a * (J * star a * J) = 1
    rw [← Matrix.inv_eq_left_inv hleft, Matrix.mul_nonsing_inv _ hdet]
  · have hx : (x : I → A) i = 1 := by
      change ((if i = d then u else 1 : Aˣ) : A) = 1
      rw [ite_eq_right hi, Units.val_one]
    rw [hx, (signatureAdjoint _ _).apply_one, mul_one]

theorem ballUnitaryMatrix_lift (a : A) (ha : star a * J * a = J) :
    ballUnitaryMatrix r d (ballUnitaryLift (d := d) a ha) = a := by
  have hleft : (J * star a * J) * a = 1 := by
    calc (J * star a * J) * a = J * (star a * J * a) := by simp only [mul_assoc]
      _ = 1 := by rw [ha, signatureMatrix_sq]
  have hu := (Matrix.isUnit_iff_isUnit_det a).mpr (Matrix.isUnit_det_of_left_inverse hleft)
  change ((if d = d then hu.unit else 1 : Aˣ) : A) = a
  rw [ite_eq_left rfl, IsUnit.unit_spec]

/-- The compact subgroup projects onto the whole stabilizer of the origin. -/
theorem range_ballUnitaryCompactMatrix :
    Set.range (ballUnitaryCompactMatrix (r := r) (d := d)) = ballStabilizerSet r := by
  refine Set.Subset.antisymm (by rintro _ ⟨k, rfl⟩; exact ballUnitaryCompactMatrix_mem k) ?_
  intro a ha
  let g : G := ballUnitaryLift a ha.1
  have hg : ballUnitaryMatrix r d g = a := ballUnitaryMatrix_lift a ha.1
  have hmem : g ∈ K := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    change harrisBallCoordinates (ballUnitaryMatrix r d g, 0) = 0
    rw [hg]
    exact ha.2
  exact ⟨⟨g, hmem⟩, hg⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "P" => ballPolynomialSpace W
local notation "L²" => Lp F 2 (ballMeasure r)

/-- The isometric action on the weighted polynomial closure. -/
def ballUnitaryPolynomialAction : G →* (P →L[ℂ] P) :=
  ballPolynomialAction τ W hτ hW (ballUnitaryMatrix r d) harrisUnitaryMatrix_preserves_signature

theorem coe_ballUnitaryPolynomialAction (g : G) (v : P) :
    (ballUnitaryPolynomialAction W τ hτ hW g v : L²) = ballUnitaryAction d τ g v := rfl

theorem norm_ballUnitaryPolynomialAction (g : G) (v : P) :
    ‖ballUnitaryPolynomialAction W τ hτ hW g v‖ = ‖v‖ :=
  norm_ballPolynomialAction_apply τ W hτ hW _ _ g v

theorem continuous_ballUnitaryPolynomialAction [Fintype I] :
    Continuous (fun p : G × P => ballUnitaryPolynomialAction W τ hτ hW p.1 p.2) := by
  let _ : FirstCountableTopology G := firstCountableTopology_harrisBallUnitaryGroup
  exact continuous_ballPolynomialAction τ W hτ hW (ballUnitaryMatrix r d)
    harrisUnitaryMatrix_preserves_signature continuous_ballUnitaryMatrix

end Langlands.Shimura
