import Langlands.Covering.GenuineAutomorphicForms
import Langlands.Covering.KazhdanPatterson.KPRealRotationFourier

/-! # Amplitudes on the real double rotation circle -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic
open scoped Real

local notation "R" => KPRealRotationCircle

private theorem kpRealRotation_periodic {f : ℝ → ℂ}
    (hanti : Function.Antiperiodic f (2 * π)) : Function.Periodic f (4 * π) := by
  convert hanti.periodic_two_mul using 1
  ring

/-- The continuous double-circle amplitude determined by an antiperiodic real function. -/
def kpRealRotationAmplitude {f : ℝ → ℂ} (hf : Continuous f)
    (hanti : Function.Antiperiodic f (2 * π)) : C(R, ℂ) :=
  ⟨(kpRealRotation_periodic hanti).lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (4 * π))).continuous_iff.mpr hf⟩

@[simp] theorem kpRealRotationAmplitude_coe {f : ℝ → ℂ} (hf : Continuous f)
    (hanti : Function.Antiperiodic f (2 * π)) (t : ℝ) :
    kpRealRotationAmplitude hf hanti (t : R) = f t :=
  Function.Periodic.lift_coe (kpRealRotation_periodic hanti) t

theorem kpRealRotationTranslate_amplitude {f : ℝ → ℂ} (hf : Continuous f)
    (hanti : Function.Antiperiodic f (2 * π)) :
    kpRealRotationTranslate ((2 * π : ℝ) : R) (kpRealRotationAmplitude hf hanti) =
      -kpRealRotationAmplitude hf hanti := by
  ext t
  induction t using QuotientAddGroup.induction_on with
  | _ t =>
    simp only [kpRealRotationTranslate_apply, ← AddCircle.coe_add, ContinuousMap.neg_apply,
      kpRealRotationAmplitude_coe]
    rw [add_comm]
    exact hanti t

/-- A genuine function is antiperiodic along a rotation lift whose full turn acts by `-1`. -/
theorem isGenuine_coveredRealRotation_antiperiodic
    {E A : Type*} [Group E] [Group A] {ι : A →* E} {ε : A →* ℂˣ}
    {k : ℝ → E} (hk : ∀ s t, k (s + t) = k s * k t) {a : A}
    (hturn : k (2 * π) = ι a) (hε : (ε a : ℂ) = -1)
    {f : E → ℂ} (hf : IsGenuine ι ε f) (g : E) :
    Function.Antiperiodic (fun t => f (k t * g)) (2 * π) := by
  intro t
  change f (k (t + 2 * π) * g) = -f (k t * g)
  rw [add_comm t, hk, hturn, mul_assoc, hf, hε, neg_one_mul]

end Langlands.KazhdanPatterson
