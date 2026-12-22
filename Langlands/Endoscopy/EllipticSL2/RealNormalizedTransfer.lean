import Langlands.Endoscopy.EllipticSL2.RealTestTransfer
import Langlands.Endoscopy.EllipticSL2.RealLambda

/-! # Tate-normalized real elliptic transfer and its character dependence -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

variable {d : ℝ} [Fact (¬ IsSquare d)]

theorem real_lectureFactor_eq (L : ℂ) (z : Torus d) :
    lectureFactor AbsoluteValue.abs L z = baseFactor AbsoluteValue.abs L z := by
  have he : normWeight d 2 = 1 := by
    rw [normWeight, dite_eq_left two_ne_zero, (localStatement.2.1 d).2, Units.val_mk0]
    norm_num
  rw [lectureFactor_eq _ _ (localStatement.2.1 d).1, he, one_mul]

theorem real_baseFactor (a : ℝˣ) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    baseFactor AbsoluteValue.abs (realLambda a) z =
      normWeight d (a : ℝ) * Complex.I * (2 * (Real.sqrt (-d) : ℂ) * (z.val.val.im : ℂ)) := by
  have hm : Matches z (embed d z) := ⟨hz,rfl⟩
  rw [baseFactor, realLambda_eq d, mul_assoc (normWeight _ _ * Complex.I), rootFactor,
    hm.trace_sq_sub_four]
  exact congrArg (_ * ·) (signed_discriminant hz)

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (t : ℝˣ)

/-- Transfer at the additive character `x ↦ exp(2πiax)` and pinning scale `t`. -/
def realTransfer : groupTests →ₗ[ℂ] torusTests d := testTransfer μ dt (realLambda a) t

theorem realTransfer_inv (f : groupTests) (z : Torus d) :
    (realTransfer a μ dt t f).val z⁻¹ = (realTransfer a μ dt t f).val z :=
  testTransfer_inv μ dt (realLambda a) t f z

theorem realTransfer_scale (c : ℝˣ) :
    realTransfer (c * a) μ dt t = normWeight d (c : ℝ) • realTransfer a μ dt t := by
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF,hK,hE⟩ := exists_extension matrixCoords_proper.continuous f
  apply Subtype.ext
  rw [LinearMap.smul_apply, realTransfer, realTransfer, Submodule.coe_smul_of_tower,
    testTransfer_eq μ dt _ _ f hF hK hE, testTransfer_eq μ dt _ _ f hF hK hE]
  funext z
  rw [Pi.smul_apply, smul_eq_mul, transfer, transfer, transferPlane, transferPlane,
    realLambda_scale d]
  ring

theorem realTransfer_scale_eq (c : ℝˣ) :
    realTransfer (c * a) μ dt t = realTransfer a μ dt (c * t) := by
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF,hK,hE⟩ := exists_extension matrixCoords_proper.continuous f
  apply Subtype.ext
  rw [realTransfer, realTransfer, testTransfer_eq μ dt _ _ f hF hK hE,
    testTransfer_eq μ dt _ _ f hF hK hE]
  funext z
  rw [transfer, transfer, transferPlane, transferPlane, realLambda_scale d,
    Units.val_mul, normWeight_mul (localStatement.2.1 d).1]
  ring

theorem exists_realTransfer [BorelSpace (Torus d)] [dt.IsHaarMeasure] :
    ∃ m : RegularMeasures d (-1), (∀ z hz, CompatibleOrbits μ dt (m z hz)) ∧
      ∀ (f : groupTests) (g : torusTests d),
        Transfers f.val AbsoluteValue.abs (realLambda a) t m g.val ↔ g = realTransfer a μ dt t f :=
  exists_testTransfer μ dt (realLambda a) t

variable {u : ℝˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) (f : groupTests) (g : torusTests d)

include hu h

theorem transfers_iff_eq_realTransfer :
    Transfers f.val AbsoluteValue.abs (realLambda a) t m g.val ↔ g = realTransfer a μ dt t f :=
  transfers_iff_eq_testTransfer μ dt (realLambda a) t hu h f g

theorem transfersRoot_iff_eq_realTransfer :
    TransfersRoot f.val AbsoluteValue.abs (realLambda a) t m
      (genuineEquiv (localStatement.2.1 d).1 g.val) ↔ g = realTransfer a μ dt t f := by
  rw [transfersRoot_iff _ _ _ _ _ _ ((realLambda_sq a).trans (weight_neg_one d).symm),
    transfers_iff_eq_realTransfer a μ dt t hu h f g]

theorem transfersAuxiliary_iff_eq_realTransfer
    (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    TransfersAuxiliary f.val AbsoluteValue.abs (realLambda a) t ρ χ θ s m
      (auxiliaryComparison ρ (localStatement.2.1 d).1
        (genuineEquiv (localStatement.2.1 d).1 g.val)) ↔ g = realTransfer a μ dt t f := by
  rw [transfersAuxiliary_iff _ _ _ _ ρ χ θ s _ _ hχ hθ,
    transfersRoot_iff_eq_realTransfer a μ dt t hu h f g]

theorem realTransfer_lecture {z : Torus d} (hz : z.val.val.im ≠ 0) :
    (realTransfer a μ dt 1 f).val z =
      lectureFactor AbsoluteValue.abs (realLambda a) z * orbitalDifference (m z hz) f.val := by
  have he := (transfers_iff_eq_realTransfer a μ dt 1 hu h f _).mpr rfl
  have hp := (transfers_iff_difference _ _ _ _ (localStatement.2.1 d).1 m hu _).mp he z hz
  simpa only [real_lectureFactor_eq, Units.val_one, normWeight_one, one_mul] using hp

theorem realTransfer_explicit {z : Torus d} (hz : z.val.val.im ≠ 0) :
    (realTransfer a μ dt t f).val z = normWeight d (t : ℝ) * normWeight d (a : ℝ) *
      Complex.I * 2 * (Real.sqrt (-d) : ℂ) * (z.val.val.im : ℂ) *
      orbitalDifference (m z hz) f.val := by
  have he := (transfers_iff_eq_realTransfer a μ dt t hu h f _).mpr rfl
  rw [(transfers_iff_difference _ _ _ _ (localStatement.2.1 d).1 m hu _).mp he z hz,
    real_baseFactor a hz]
  ring

end Langlands.Endoscopy.EllipticSL2
