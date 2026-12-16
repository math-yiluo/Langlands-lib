import Langlands.Global.HermitianBallSections
import Langlands.Global.HermitianFrameBall

/-! # The two translated sections have the expected real fiber volumes -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

section Translation
variable {D : Type} [NormedRing D] [NormedAlgebra ℝ D]
    (ρ : AlgebraInvolution ℝ D) (d : D) (hd : ρ d = d) (h : IsUnit d)

/-- Move the first vector to `(1,1,0)` while fixing the middle vector. -/
def frameBallTranslation : frameUnitary ρ d :=
  frameBallRadical ρ d hd (-(↑h.unit⁻¹ : D)) 0 (by simp)

theorem frameBallTranslation_apply (x y z : D) :
    (frameBallTranslation ρ d hd h).val (x,y,z) =
      (x - (↑h.unit⁻¹ : D) * z,y + x + (-((2:ℝ)⁻¹ • (↑h.unit⁻¹ : D))) * z,z) := by
  have h₁ : ρ (↑h.unit⁻¹ : D) * d = 1 := by
    rw [show ρ (↑h.unit⁻¹ : D) * d = ρ (↑h.unit⁻¹ : D) * ρ d from by rw [hd],
      ← ρ.apply_mul,show d * (↑h.unit⁻¹ : D) = 1 from h.unit.mul_inv,ρ.apply_one]
  have h₂ : ρ (-(↑h.unit⁻¹ : D)) * d = -1 := by
    rw [map_neg,neg_mul,h₁]
  rw [frameBallTranslation,frameBallRadical_apply,h₂]
  simp only [neg_mul,one_mul,neg_neg,zero_add,sub_eq_add_neg]
  rw [add_right_comm y]

end Translation

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable (a : rationalLevels σ)
local notation "τ" => σ.baseChange ℝ
open Filter Metric
open scoped _root_.Topology

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (e : S ≃ₗ[ℝ] σ.realSkew)
local notation "E" => (S × A × A)
local notation "b" => realLevel σ a
local notation "hb" => realLevel_symmetric σ a

/-- The skew coordinate in the real algebra. -/
def frameBallSkew : S →L[ℝ] A :=
  (σ.realSkew.subtype.comp e.toLinearMap).toContinuousLinearMap

theorem frameBallSkew_mem (z : S) : τ (frameBallSkew σ e z) = -frameBallSkew σ e z :=
  (e z).property

local notation "w" => frameBallSkew σ e
local notation "hw" => frameBallSkew_mem σ e

variable (h : IsUnit (realLevel σ a))
local notation "t" => frameBallTranslation τ b hb h
local notation "j" => (Units.val h.unit⁻¹)

/-- The natural differential of the line multiplier in skew coordinates. -/
def frameBallLine : S →L[ℝ] A :=
  (LinearMap.mulLeft ℝ j).toContinuousLinearMap.comp w

variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "V" => (Fin r → ℝ)
local notation "F" => realLevelChart σ a c
local notation "Q" => LinearMap.mulLeft ℝ (-((2:ℝ)⁻¹ • j))

set_option maxHeartbeats 1000000 in
/-- The translated null section has the common leading coefficient. -/
theorem hasRealFrameBall_nullSection
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx))) :
    HasRealFrameBall σ a 0 dx dw dy
      (fun z => (t * frameNullSection τ b hb w hw z).val (0,1,0))
      (frameBallFactor σ c e dx dv) := by
  have hv := hasFrameVariation_nullSection τ b hb w hw
  obtain ⟨d,hd,he⟩ := hv.translate t (0,1,0)
  refine hasRealFrameBall_null σ a c e hm (LinearMap.mulLeft ℝ (-j)) Q ?_ hd ?_ ?_
  · exact Eventually.of_forall fun z => ((t * frameNullSection τ b hb w hw z).property
      (0,1,0) (0,1,0)).trans (by simp [framePair,realLevel])
  · rw [hv.one,mul_one,frameBallTranslation_apply]
    simp
  · intro z y x
    rw [he]
    simp only [mul_one,mul_zero,sub_zero,frameBallTranslation_apply]
    simp only [sub_eq_add_neg,LinearMap.mulLeft_apply,neg_mul]
    rfl

set_option maxHeartbeats 1000000 in
/-- The translated unit section has the regular determinant multiplier. -/
theorem hasRealFrameBall_unitSection
    {u : S → frameLineGroup τ b} (hu : IsFrameLineVariation τ b u (frameBallLine σ a e h))
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx))) :
    HasRealFrameBall σ a a dx dw dy
      (fun z => (t * frameUnitSection τ b hb u z).val (1,0,0))
      (|LinearMap.det (LinearMap.mulLeft ℝ b)| * frameBallFactor σ c e dx dv) := by
  have hv := hasFrameVariation_unitSection τ b hb hu
  obtain ⟨d,hd,he⟩ := hv.translate t (1,0,0)
  refine hasRealFrameBall_unit σ a c e hm h.unit Q ?_ hd ?_ ?_
  · exact Eventually.of_forall fun z => ((t * frameUnitSection τ b hb u z).property
      (1,0,0) (1,0,0)).trans (by simp [framePair])
  · rw [hv.one,mul_one,frameBallTranslation_apply]
    simp
  · intro z y x
    rw [he]
    simp only [mul_one,mul_zero,zero_add,frameBallTranslation_apply,LinearMap.mulLeft_apply,neg_mul]
    rfl

end Langlands.Global.WeilSiegel
