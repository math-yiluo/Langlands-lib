import Langlands.Global.HermitianRealCoarea
import Langlands.Global.FiberBallVolume

/-! # Moving a real Hermitian frame to nearby levels -/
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
local notation "P" => (A × σ.realSkew × Aˣ)
variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "V" => (Fin r → ℝ)
local notation "τ" => σ.baseChange ℝ
local notation "L" => traceLevelLift σ c ℝ
local notation "Q" => (traceLevelLinear σ c ℝ) ∘ realFrameValue σ a
local notation "F" => realLevelChart σ a c
local notation "I" i:max => (fun j => algebraMap ℚ ℝ (levelTraceCoordinates σ c i j))
open Filter Metric
open scoped _root_.Topology

/-- Change the last entry by the unique increment giving level change `v`
with no skew change when the middle entry is a unit. -/
def frameLevelShift (v : V) (x : X) : X :=
  (x.1,x.2.1,x.2.2 + Ring.inverse (τ x.2.1) * ((2 : ℝ)⁻¹ • L v))

theorem frameLevelShift_injective (v : V) : Function.Injective (frameLevelShift σ c v) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simp only [frameLevelShift,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,he⟩ := h
  rw [add_right_cancel he]

theorem frameLevelShift_chart (i v : V) (p : P) :
    frameLevelShift σ c v (F (i,p)) = F (i + v,p) := by
  unfold frameLevelShift realLevelChart AlgebraInvolution.hyperbolicLast
  simp only [← AlgebraInvolution.units_val,Ring.inverse_unit,map_add,add_sub_right_comm (L i),
    smul_add,add_right_comm _ ((2:ℝ)⁻¹ • L v),mul_add,add_assoc]

private theorem mem_frameChart {t : rationalLevels σ} (x : X)
    (hx : realFrameValue σ a x = realLevel σ t) (hy : IsUnit x.2.1) :
    ∃ p, F (I t,p) = x := by
  refine ⟨(x.1,⟨(τ).hyperbolicSkew x.2.1 x.2.2,(τ).apply_hyperbolicSkew _ _⟩,hy.unit),?_⟩
  rw [realLevelChart_rational]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (τ).hyperbolicLast (realLineValue σ a) (realLevel σ t) x.1 hy.unit
    ((τ).hyperbolicSkew hy.unit x.2.2) = x.2.2
  rw [← hx]
  exact (τ).hyperbolicLast_value_skew (realLineValue σ a) _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a parametrization of a single level using the trace tuple. -/
def frameFiberLift (g : E → X) (z : V × E) : X := frameLevelShift σ c z.1 (g z.2)

omit [NormedSpace ℝ E] in
theorem isFiberChartLift_frameFiberLift {g : E → X} (t : rationalLevels σ)
    (hg : ∀ᶠ x in 𝓝 (0 : E), realFrameValue σ a (g x) = realLevel σ t ∧ IsUnit (g x).2.1) :
    IsFiberChartLift Q F (I t) g (frameFiberLift σ c g) := by
  refine ⟨realLevelChart_trace σ a c,?_⟩
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hg] with z hz
  obtain ⟨p,hp⟩ := mem_frameChart σ a c (g z.2) hz.1 hz.2
  change Q (frameLevelShift σ c z.1 (g z.2)) = _ ∧ frameLevelShift σ c 0 (g z.2) = _ ∧ _
  constructor
  · rw [← hp,frameLevelShift_chart]
    exact realLevelChart_trace σ a c _
  constructor
  · simp [frameLevelShift]
  · intro y
    rw [← frameLevelShift_chart]
    exact (frameLevelShift_injective σ c z.1).eq_iff

set_option maxHeartbeats 700000 in
/-- At a frame with middle entry one the extra tangent coordinate is just
half of the lifted level increment in the last entry. -/
theorem hasStrictFDerivAt_frameFiberLift {g : E → X} {d : E →L[ℝ] X} {D : (V × E) →L[ℝ] X}
    (hg : HasStrictFDerivAt g d 0) (h₀ : (g 0).2.1 = 1)
    (hD : ∀ z, D z = ((d z.2).1,(d z.2).2.1,(d z.2).2.2 + (2 : ℝ)⁻¹ • L z.1)) :
    HasStrictFDerivAt (frameFiberLift σ c g) D 0 := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have h := hg.comp (0 : V × E) (ContinuousLinearMap.snd ℝ V E).hasStrictFDerivAt
  have hs := (τ).linear.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V × E) h.snd.fst
  have h1 : ((τ).linear.toContinuousLinearMap ∘ (fun z : V × E => (g z.2).2.1)) 0 = 1 := by
    change τ (g 0).2.1 = 1
    rw [h₀,AlgebraInvolution.apply_one]
  have hi := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)
  rw [Units.val_one,← h1] at hi
  have hu := hi.comp (0 : V × E) hs
  let M : (V × E) →L[ℝ] A := (2 : ℝ)⁻¹ •
    ((L).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ V E))
  have hv := hu.mul' (M.hasStrictFDerivAt (x := 0))
  have ht := h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.add hv))
  convert ht using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro z
  rw [hD]
  simp [h₀,M,AlgebraInvolution.apply_one]

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 900000 in
/-- Volume, local image and measurability of a chart on a real Hermitian level.
The augmented differential includes the half-level in the last entry. -/
theorem frameMeasure_ball_volume (t : rationalLevels σ)
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx)))
    {g : E → X} {d : E →L[ℝ] X} (D : (V × E) ≃L[ℝ] X)
    (ht : ∀ᶠ x in 𝓝 (0 : E), realFrameValue σ a (g x) = realLevel σ t)
    (hg : HasStrictFDerivAt g d 0) (h₀ : (g 0).2.1 = 1)
    (hD : ∀ z, D z = ((d z.2).1,(d z.2).2.1,(d z.2).2.2 + (2 : ℝ)⁻¹ • L z.1)) :
    HasBallImageVolume g (frameMeasure σ a dx dw dy t) (finrank ℝ E)
      ((dx.prod (dx.prod dx)).real (D '' ball 0 1) / dv.real (ball 0 1)) ∧
    Filter.map g (𝓝 0) = 𝓝[realFrameValue σ a ⁻¹' {realLevel σ t}] (g 0) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, MeasurableSet (g '' ball 0 r) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hu : ∀ᶠ x in 𝓝 (0 : E), IsUnit (g x).2.1 := by
    apply hg.hasFDerivAt.continuousAt.snd.fst.eventually
    exact Units.isOpenEmbedding_val.isOpen_range.mem_nhds (show IsUnit (g 0).2.1 by rw [h₀]; exact isUnit_one)
  have hh := isFiberChartLift_frameFiberLift σ a c t (ht.and hu)
  have hd := hasStrictFDerivAt_frameFiberLift σ c (D := D.toContinuousLinearMap) hg h₀ hD
  have hQ : Measurable Q := ((traceLevelLinear σ c ℝ).continuous_of_finiteDimensional.comp
    (realFrameValue_smooth σ a).continuous).measurable
  refine ⟨?_,?_,?_⟩
  · have he : (fun y => F (I t,y)) = frameChart σ a t := funext (realLevelChart_rational σ a c t)
    have hf : Measurable (fun y => F (I t,y)) := he.symm ▸ (continuous_frameChart σ a t).measurable
    let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    let : (dx.prod (dx.prod dx)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hv := hh.volume hd hQ hm hf
    rw [he] at hv
    exact hv
  · apply le_antisymm
    · exact tendsto_nhdsWithin_iff.mpr ⟨hg.hasFDerivAt.continuousAt.tendsto,ht⟩
    rw [hh.map_nhds hd]
    apply nhdsWithin_mono
    intro x hx
    change realFrameValue σ a x = _ at hx
    change (traceLevelLinear σ c ℝ) (realFrameValue σ a x) = I t
    rw [hx,← show L (I t) = realLevel σ t from traceLevelLift_rational σ c ℝ t]
    exact traceLevelLinear_lift σ c ℝ _
  · filter_upwards [hh.balls hd] with r hr
    rw [hr.2.1]
    exact (hQ (measurableSet_singleton _)).inter hr.1.measurableSet

end Langlands.Global.WeilSiegel
