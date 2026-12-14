import Langlands.Global.HermitianPlaneMeasure
import Langlands.Global.HermitianLevelLift
import Langlands.Global.HermitianFrameMeasure

/-! # Real disintegration in trace coordinates -/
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
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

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
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace
variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "V" => (Fin r → ℝ)
local notation "τ" => σ.baseChange ℝ

/-- The real fiber chart with a variable real trace tuple. -/
def realLevelChart (z : V × P) : X :=
  (z.2.1, z.2.2.2, (τ).hyperbolicLast (realLineValue σ a) (traceLevelLift σ c ℝ z.1)
    z.2.1 z.2.2.2 z.2.2.1)

theorem realLevelChart_rational (t : rationalLevels σ) (p : P) :
    realLevelChart σ a c ((fun i => algebraMap ℚ ℝ (levelTraceCoordinates σ c t i)), p) =
      frameChart σ a t p := by
  simp only [realLevelChart, traceLevelLift_rational, frameChart, realLevel]

theorem realFrameValue_realLevelChart (z : V × P) :
    realFrameValue σ a (realLevelChart σ a c z) = traceLevelLift σ c ℝ z.1 :=
  ((τ).hyperbolicValue_skew_last (realLineValue σ a) _ (traceLevelLift_symmetric σ c ℝ z.1)
    _ (realLineValue_symmetric σ a z.2.1) z.2.2.2 z.2.2.1 z.2.2.1.property).1

theorem realLevelChart_trace (z : V × P) :
    traceLevelTuple σ c ℝ (realFrameValue σ a (realLevelChart σ a c z)) = z.1 := by
  rw [realFrameValue_realLevelChart]
  exact traceLevelLinear_lift σ c ℝ z.1

theorem continuous_realLevelChart : Continuous (realLevelChart σ a c) := by
  have hi := (τ).linear.continuous_of_finiteDimensional
  have hinv : Continuous (fun y : Aˣ => (↑((τ).units y)⁻¹ : A)) := by
    simp only [← AlgebraInvolution.units_inv, AlgebraInvolution.units_val]
    exact hi.comp (Units.continuous_val.comp continuous_inv)
  have hq := (realLineValue_smooth σ a).continuous
  have hl := (traceLevelLift σ c ℝ).continuous_of_finiteDimensional
  unfold realLevelChart AlgebraInvolution.hyperbolicLast
  exact continuous_snd.fst.prodMk ((Units.continuous_val.comp continuous_snd.snd.snd).prodMk
    ((hinv.comp continuous_snd.snd.snd).mul (by fun_prop)))

variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]

private theorem normalize_level_measure :
    ∃ dv : Measure V, dv.IsAddHaarMeasure ∧ MeasurePreserving (realLevelSkewEquiv σ c) (dv.prod dw) dx := by
  let e := (realLevelSkewEquiv σ c).toContinuousLinearEquiv
  let dv : Measure V := addHaar
  let : dv.IsAddHaarMeasure := inferInstanceAs (addHaar (G := V)).IsAddHaarMeasure
  let : (dv.prod dw).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let ν := dx.map e.symm
  let : ν.IsAddHaarMeasure := e.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map dx
    e.symm.continuous e.continuous
  let k := addHaarScalarFactor ν (dv.prod dw)
  have hk : 0 < k := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨k • dv, IsAddHaarMeasure.nnreal_smul _ hk.ne', e.continuous.measurable, ?_⟩
  rw [Measure.prod_smul_left, ← show ν = k • dv.prod dw from isAddLeftInvariant_eq_smul _ _]
  change Measure.map e (Measure.map e.symm dx) = dx
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    e.self_comp_symm, Measure.map_id]

omit [IsSimpleRing B] in
private theorem level_permutation (dv : Measure V) (dy : Measure Aˣ) [dv.IsAddHaarMeasure] [dy.IsHaarMeasure] :
    MeasurePreserving (fun z : V × P => (z.2.1, z.2.2.2, z.1, z.2.2.1))
      (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dy.prod (dv.prod dw))) := by
  have h1 := (measurePreserving_prodAssoc dv dx (dw.prod dy)).symm MeasurableEquiv.prodAssoc
  have h2 := (measurePreserving_swap (μ := dv) (ν := dx)).prod (MeasurePreserving.id (dw.prod dy))
  have h3 := measurePreserving_prodAssoc dx dv (dw.prod dy)
  have h4 := (measurePreserving_prodAssoc dv dw dy).symm MeasurableEquiv.prodAssoc
  have h5 := (measurePreserving_swap (μ := dv.prod dw) (ν := dy)).comp h4
  exact ((MeasurePreserving.id dx).prod h5).comp (h3.comp (h2.comp h1))

set_option maxHeartbeats 1000000 in
/-- Choose level and unit Haar measures so that the chart disintegrates the
product of three copies of the given additive Haar measure. -/
theorem exists_measurePreserving_realLevelChart :
    ∃ dv : Measure V, dv.IsAddHaarMeasure ∧ ∃ dy : Measure Aˣ, dy.IsHaarMeasure ∧
      MeasurePreserving (realLevelChart σ a c) (dv.prod (dx.prod (dw.prod dy)))
        (dx.prod (dx.prod dx)) := by
  obtain ⟨dv, hv, he⟩ := normalize_level_measure σ c dx dw
  obtain ⟨dy, hy, hj⟩ := exists_measurePreserving_unitPlaneChart τ dx
    (fun x => det_mulRight_eq_mulLeft (K := ℚ) (B := B) ℝ x)
  let ρ := dx.prod (dw.prod dy)
  let q := fun p : P => traceLevelLinear σ c ℝ (realLineValue σ a p.1)
  have hq : Continuous q := (traceLevelLinear σ c ℝ).continuous_of_finiteDimensional.comp
    ((realLineValue_smooth σ a).continuous.comp continuous_fst)
  have htrans : MeasurePreserving (fun z : P × V => (z.1, -q z.1 + z.2))
      (ρ.prod dv) (ρ.prod dv) := by
    refine (MeasurePreserving.id ρ).skew_product (g := fun p v => -q p + v)
      ((hq.neg.comp continuous_fst).add continuous_snd).measurable ?_
    exact ae_of_all _ fun p => map_add_left_eq_self dv (-q p)
  have ht := (measurePreserving_swap (μ := ρ) (ν := dv)).comp
    (htrans.comp (measurePreserving_swap (μ := dv) (ν := ρ)))
  have hp := level_permutation σ dx dw dv dy
  have hm := ((MeasurePreserving.id dx).prod (hj.comp ((MeasurePreserving.id dy).prod he))).comp
    (hp.comp ht)
  refine ⟨dv, hv, dy, hy, ?_⟩
  suffices hh : realLevelChart σ a c = fun z : V × P =>
      (z.2.1, unitPlaneChart τ (z.2.2.2, realLevelSkewEquiv σ c (-q z.2 + z.1, z.2.2.1))) by
    rw [hh]
    exact hm
  funext z
  rw [realLevelSkewEquiv_apply, add_comm (-q z.2), ← sub_eq_add_neg, map_sub]
  unfold q
  rw [traceLevelLift_of_symmetric σ c ℝ (realLineValue_symmetric σ a z.2.1)]
  rfl

omit [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] in
theorem isCompact_preimage_realLevelChart {K : Set X} (hK : IsCompact K)
    (hunit : ∀ p ∈ K, IsUnit p.2.1) : IsCompact (realLevelChart σ a c ⁻¹' K) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let w : X → σ.realSkew := fun p => ⟨(τ).hyperbolicSkew p.2.1 p.2.2,
    (τ).apply_hyperbolicSkew _ _⟩
  have hw : Continuous w := by
    have hi : Continuous τ := (τ).linear.continuous_of_finiteDimensional
    unfold w AlgebraInvolution.hyperbolicSkew
    fun_prop
  have hu : IsCompact ((Units.val : Aˣ → A) ⁻¹' ((fun p : X => p.2.1) '' K)) := by
    refine Units.isOpenEmbedding_val.isInducing.isCompact_preimage' (hK.image continuous_snd.fst) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hunit p hp
  have hv := (traceLevelLinear σ c ℝ).continuous_of_finiteDimensional.comp
    (realFrameValue_smooth σ a).continuous
  apply ((hK.image hv).prod ((hK.image continuous_fst).prod ((hK.image hw).prod hu))).of_isClosed_subset
    (hK.isClosed.preimage (continuous_realLevelChart σ a c))
  intro z hz
  let x := realLevelChart σ a c z
  refine ⟨⟨x, hz, realLevelChart_trace σ a c z⟩, ⟨x, hz, rfl⟩, ⟨x, hz, ?_⟩, x, hz, rfl⟩
  exact Subtype.ext ((τ).hyperbolicValue_skew_last (realLineValue σ a)
    _ (traceLevelLift_symmetric σ c ℝ z.1) _ (realLineValue_symmetric σ a z.2.1)
    z.2.2.2 z.2.2.1 z.2.2.1.property).2

end Langlands.Global.WeilSiegel
