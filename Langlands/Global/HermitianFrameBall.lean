import Langlands.Global.HermitianFrameLift
import Langlands.Global.HermitianFrameJacobian

/-! # Leading real volume coefficients at the two frame levels -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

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
variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "V" => (Fin r → ℝ)
local notation "τ" => σ.baseChange ℝ
local notation "L" => traceLevelLift σ c ℝ
local notation "F" => realLevelChart σ a c
open Filter Metric
open scoped _root_.Topology

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (e : S ≃ₗ[ℝ] σ.realSkew)
local notation "E" => (S × A × A)

/-- The common coordinate change combines half the level with the skew parameter. -/
def frameBallCoordinates : (V × E) ≃L[ℝ] X :=
  let f := ((LinearEquiv.refl ℝ V).prodCongr e).trans (realLevelSkewEquiv σ c)
  ((LinearEquiv.prodAssoc ℝ V S (A × A)).symm.trans
    (f.prodCongr (LinearEquiv.refl ℝ (A × A)))).toContinuousLinearEquiv

theorem frameBallCoordinates_apply (v : V) (z : S) (b x : A) :
    frameBallCoordinates σ c e (v,z,b,x) = (realLevelSkewEquiv σ c (v,e z),b,x) := rfl

/-- The common part of the two coefficients for the frame measures. -/
def frameBallFactor (dx : Measure A) (dv : Measure V) : ℝ :=
  (dx.prod (dx.prod dx)).real (frameBallCoordinates σ c e '' ball 0 1) / dv.real (ball 0 1)

theorem frameBallFactor_pos {dx : Measure A} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] : 0 < frameBallFactor σ c e dx dv := by
  let D := frameBallCoordinates σ c e
  let : MeasurableSpace S := borel _
  let : BorelSpace S := ⟨rfl⟩
  let μ := dx.prod (dx.prod dx)
  let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let η := μ.map D.symm
  let : η.IsAddHaarMeasure := D.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map μ
    D.symm.continuous D.continuous
  have he : η (ball 0 1) = μ (D '' ball 0 1) := by
    rw [show η = _ from rfl,Measure.map_apply D.symm.continuous.measurable measurableSet_ball,
      D.image_eq_preimage_symm]
  unfold frameBallFactor
  apply div_pos
  · change 0 < (μ (D '' ball 0 1)).toReal
    rw [← he]
    exact ENNReal.toReal_pos (measure_ball_pos η 0 one_pos).ne' measure_ball_ne_top
  · exact ENNReal.toReal_pos (measure_ball_pos dv 0 one_pos).ne' measure_ball_ne_top

/-- Local image and measure information used for an orbit on a real frame level. -/
structure HasRealFrameBall (t : rationalLevels σ) (dx : Measure A) (dw : Measure σ.realSkew)
    (dy : Measure Aˣ) (g : E → X) (k : ℝ) : Prop where
  volume : HasBallImageVolume g (frameMeasure σ a dx dw dy t) (finrank ℝ E) k
  nhds : Filter.map g (𝓝 0) = 𝓝[realFrameValue σ a ⁻¹' {realLevel σ t}] (g 0)
  measurable : ∀ᶠ r : ℝ in 𝓝[>] 0, MeasurableSet (g '' ball 0 r)

set_option maxHeartbeats 800000 in
private theorem realFrameBall_of_jacobian (t : rationalLevels σ)
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx)))
    {g : E → X} {d : E →L[ℝ] X} (J : X →ₗ[ℝ] X) (hj : LinearMap.det J ≠ 0)
    (ht : ∀ᶠ x in 𝓝 (0 : E), realFrameValue σ a (g x) = realLevel σ t)
    (hg : HasStrictFDerivAt g d 0) (h₀ : (g 0).2.1 = 1)
    (hD : ∀ v z b x, J (realLevelSkewEquiv σ c (v,e z),b,x) =
      ((d (z,b,x)).1,(d (z,b,x)).2.1,(d (z,b,x)).2.2 + (2 : ℝ)⁻¹ • L v)) :
    HasRealFrameBall σ a t dx dw dy g (|LinearMap.det J| * frameBallFactor σ c e dx dv) := by
  let D := (frameBallCoordinates σ c e).trans
    (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hj)).toContinuousLinearEquiv
  have hd (z) : D z = J (frameBallCoordinates σ c e z) :=
    LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hj) _
  obtain ⟨hv,hn,hr⟩ := frameMeasure_ball_volume σ a c t hm D ht hg h₀ (by
    rintro ⟨v,z,b,x⟩
    rw [hd,frameBallCoordinates_apply]
    exact hD v z b x)
  refine ⟨?_,hn,hr⟩
  have he : D '' ball 0 1 = J '' (frameBallCoordinates σ c e '' ball 0 1) := by
    rw [image_image]
    exact congrArg (fun f => f '' ball 0 1) (funext hd)
  let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (dx.prod (dx.prod dx)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [he,measureReal_def,addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),mul_div_assoc] at hv
  exact hv

private def frameSkewPart : A →ₗ[ℝ] A :=
  σ.realSkew.subtype.comp ((LinearMap.snd ℝ V σ.realSkew).comp
    (realLevelSkewEquiv σ c).symm.toLinearMap)

private theorem frameSkewPart_apply (v : V) (w : σ.realSkew) :
    frameSkewPart σ c (realLevelSkewEquiv σ c (v,w)) = (w : A) := by
  change ((realLevelSkewEquiv σ c).symm (realLevelSkewEquiv σ c (v,w))).2.val = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 600000 in
/-- A shifted null chart with the indicated first derivative has the
common coefficient, independently of the two shear terms. -/
theorem hasRealFrameBall_null
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx)))
    {g : E → X} {d : E →L[ℝ] X} (P Q : A →ₗ[ℝ] A)
    (ht : ∀ᶠ x in 𝓝 (0 : E), realFrameValue σ a (g x) = realLevel σ 0)
    (hg : HasStrictFDerivAt g d 0) (h₀ : (g 0).2.1 = 1)
    (hd : ∀ z b x, d (z,b,x) = (x + P (e z),b + x + Q (e z),(e z : A))) :
    HasRealFrameBall σ a 0 dx dw dy g (frameBallFactor σ c e dx dv) := by
  have hj := abs_det_frameNullJacobian P Q (frameSkewPart σ c)
  have hn := abs_ne_zero.mp (hj.symm ▸ one_ne_zero :
    |LinearMap.det (frameNullJacobian P Q (frameSkewPart σ c))| ≠ 0)
  have h := realFrameBall_of_jacobian σ a c e 0 hm _ hn ht hg h₀ (by
    intro v z b x
    rw [frameNullJacobian_apply,frameSkewPart_apply,realLevelSkewEquiv_apply,hd]
    simp only [add_comm ((2 : ℝ)⁻¹ • L v)])
  rw [hj,one_mul] at h
  exact h

set_option maxHeartbeats 600000 in
/-- For the coefficient chart the multiplier of the common factor is
exactly the absolute regular determinant. -/
theorem hasRealFrameBall_unit
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx)))
    {g : E → X} {d : E →L[ℝ] X} (u : Aˣ) (Q : A →ₗ[ℝ] A)
    (ht : ∀ᶠ x in 𝓝 (0 : E), realFrameValue σ a (g x) = realLevel σ a)
    (hg : HasStrictFDerivAt g d 0) (h₀ : (g 0).2.1 = 1)
    (hd : ∀ z b x, d (z,b,x) =
      ((↑u⁻¹ : A) * (e z : A) - (↑u⁻¹ : A) * (-τ x * u),
       -τ b * u + (↑u⁻¹ : A) * (e z : A) + Q (-τ x * u), -τ x * u)) :
    HasRealFrameBall σ a a dx dw dy g
      (|LinearMap.det (LinearMap.mulLeft ℝ (u : A))| * frameBallFactor σ c e dx dv) := by
  have hj := abs_det_frameUnitJacobian τ u Q (frameSkewPart σ c)
    (det_mulRight_eq_mulLeft (K := ℚ) (B := B) ℝ _)
  have hn : LinearMap.det (frameUnitJacobian τ u Q (frameSkewPart σ c)) ≠ 0 := by
    rw [← abs_ne_zero,hj,abs_ne_zero]
    exact det_frameMultiplier_ne_zero u
  have h := realFrameBall_of_jacobian σ a c e a hm _ hn ht hg h₀ (by
    intro v z b x
    rw [frameUnitJacobian_apply,frameSkewPart_apply,realLevelSkewEquiv_apply,add_sub_cancel_right,hd])
  rw [hj] at h
  exact h

end Langlands.Global.WeilSiegel
