import Langlands.Global.HermitianFrameReduction
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter

/-! # Rational modulation of adelic frame tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff Topology

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ) (c : ℝ)

open Langlands.Automorphic.CuspidalWhittaker

/-- Evaluate the rational adelic character in real and finite coordinates. -/
def splitCharacter (x : ℝ) (y : Af) : Circle :=
  unitExp x * adelicCharacter ℚ (0, y)

theorem splitCharacter_diagonal (r : ℚ) : splitCharacter (r : ℝ) (algebraMap ℚ Af r) = 1 := by
  let x : Adeles ℚ := (algebraMap ℚ (InfiniteAdeles ℚ) r, 0)
  have hx : adelicCharacter ℚ x = unitExp (r : ℝ) := by
    rw [adelicCharacter_of_integral ℚ x (zero_mem _)]
    change unitExp (infiniteTrace ℚ (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ) r)) = _
    rw [infiniteTrace_algebraMap, Algebra.trace_self_apply]
  rw [splitCharacter, ← hx, ← AddChar.map_add_eq_mul]
  let y : Adeles ℚ := (0, algebraMap ℚ Af r)
  change adelicCharacter ℚ (x + y) = 1
  have he : x + y = algebraMap ℚ (Adeles ℚ) r := by
    apply adeles_ext <;> simp [x, y]
  rw [he, adelicCharacter_algebraMap]

/-- Phase for the unipotent translation attached to a rational functional. -/
def rationalFramePhase (u : Dual ℚ B) (p : X × Xf) : Circle :=
  splitCharacter (u.baseChange ℝ (realFrameValue σ a p.1))
    (u.baseChange Af (finiteFrameValue σ a p.2))

omit [Module.Finite ℚ B] in
theorem rationalFramePhase_eq_one (u : Dual ℚ B) (p : X × Xf) (i : rationalLevels σ)
    (hr : realFrameValue σ a p.1 = realLevel σ i)
    (hf : finiteFrameValue σ a p.2 = finiteLevel σ i) : rationalFramePhase σ a u p = 1 := by
  rw [rationalFramePhase, hr, hf, realLevel, finiteLevel, Dual.baseChange_apply_tmul, Dual.baseChange_apply_tmul,
    Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
  exact splitCharacter_diagonal (u i)

theorem ae_rationalFramePhase_eq_one
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i) (u : Dual ℚ B) :
    ∀ᵐ p ∂adelicFrameMeasure σ a dx dw dy ν m, rationalFramePhase σ a u p = 1 := by
  have : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  apply Measure.ae_sum_iff.mpr
  intro i
  apply ae_smul_measure _ _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_frameMeasure σ a dx dw dy i),
    Measure.quasiMeasurePreserving_snd.ae (hν i)] with p hr hf
  exact rationalFramePhase_eq_one σ a u p i hr.1 hf

/-- Real parameters use the angular convention of `frameAction`. -/
def adelicFrameModulation (u : Dual ℝ A) (v : Dual Af Bf) (Φ : X × Xf → ℂ) (p : X × Xf) : ℂ :=
  Φ p * (realModulation (realFrameValue σ a p.1) u : ℂ) *
    (adelicCharacter ℚ (0, v (finiteFrameValue σ a p.2)) : ℂ)

omit [Module.Finite ℚ B] in
theorem adelicFrameModulation_add (u u' : Dual ℝ A) (v v' : Dual Af Bf) (Φ : X × Xf → ℂ) :
    adelicFrameModulation σ a (u + u') (v + v') Φ =
      adelicFrameModulation σ a u v (adelicFrameModulation σ a u' v' Φ) := by
  funext p
  have he (x y : Af) : adelicCharacter ℚ (0, x + y) =
      adelicCharacter ℚ (0, x) * adelicCharacter ℚ (0, y) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    apply adeles_ext <;> simp
  simp only [adelicFrameModulation, AddChar.map_add_eq_mul, LinearMap.add_apply, he, Circle.coe_mul]
  ring

omit [Module.Finite ℚ B] in
theorem adelicFrameModulation_box (t : ℝˣ) (u : Dual ℝ A) (φ : X → ℂ) :
    adelicFrameModulation σ a u 0 (adelicFrameDilation σ t (frameBoxTest L φ)) =
      frameBoxTest L (frameAction σ a t u φ) := by
  funext p
  have he : adelicCharacter ℚ (0, 0) = 1 := (adelicCharacter ℚ).map_zero_eq_one
  by_cases hp : p.2 ∈ frameBox L <;>
    simp [adelicFrameModulation, adelicFrameDilation, frameBoxTest, frameAction, indicator, hp, he]

omit [Module.Finite ℚ B] in
theorem adelicFrameModulation_rational (u : Dual ℚ B) (Φ : X × Xf → ℂ) (p : X × Xf) :
    adelicFrameModulation σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af) Φ p =
      Φ p * (rationalFramePhase σ a u p : ℂ) := by
  rw [adelicFrameModulation, rationalFramePhase, splitCharacter, Circle.coe_mul, mul_assoc]
  rfl

variable (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)

include hν in
theorem integral_adelicFrameModulation_rational (u : Dual ℚ B) (Φ : X × Xf → ℂ) :
    ∫ p, adelicFrameModulation σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af) Φ p
        ∂adelicFrameMeasure σ a dx dw dy ν m =
      ∫ p, Φ p ∂adelicFrameMeasure σ a dx dw dy ν m := by
  apply integral_congr_ae
  filter_upwards [ae_rationalFramePhase_eq_one σ a dx dw dy ν m hν u] with p hp
  rw [adelicFrameModulation_rational, hp, Circle.coe_one, mul_one]

include hν in
theorem adelicFrameDiscrepancy_modulation (u : Dual ℚ B) (Φ : X × Xf → ℂ) :
    adelicFrameDiscrepancy σ a dx dw dy ν m c
      (adelicFrameModulation σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af) Φ) =
    adelicFrameDiscrepancy σ a dx dw dy ν m c Φ := by
  unfold adelicFrameDiscrepancy
  rw [integral_adelicFrameModulation_rational σ a dx dw dy ν m hν,
    integral_adelicFrameModulation_rational σ a dx dw dy ν (fun _ => c) hν]

end Langlands.Global.WeilSiegel
