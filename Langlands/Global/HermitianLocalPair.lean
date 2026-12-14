import Langlands.Global.HermitianPlaneScaling
import Langlands.Global.WeightedPair

/-! # Local absolute continuity for the first two finite coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

local notation "P" => (A × σ.realSkew × Aˣ)
local notation "X" => (A × A × A)
open scoped Pointwise ENNReal
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace Bf :=
  (finiteCoordinates (B := B)).symm.totallyDisconnectedSpace

/-- The diagonal line coordinate and the first hyperbolic coordinate. -/
def finiteFramePair (v : Xf) : Bf × Bf := (v.1,v.2.1)

variable [IsSimpleRing B]
set_option maxHeartbeats 1300000 in
private theorem ae_pair_weight {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (hsum : HasCompactOpenPhaseSums σ a b)
    (μ : Measure Bf) [μ.IsAddHaarMeasure] (hac : ξ.map (fun z => z.2.2.1) ≪ μ)
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hs : K ⊆ U)
    (x₀ : Bf) {T : Set Bf} (ht : IsCompact T) (hto : IsOpen T) (htn : T.Nonempty)
    (h : ∀ x ∈ T, ∀ y ∈ K, finiteDiagonalTuple σ a c x - finiteDiagonalTuple σ a c x₀ ∈
      finitePlaneLinear σ c y '' (U : Set Bf)) (φ : SchwartzMap X ℂ) (hφ : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ (φ x).re) {R : Bf × Bf → Prop} (hr : ∀ᵐ w ∂μ.prod μ, R w) :
    ∀ᵐ z ∂ξ, 0 < (planeRectangleTest T K U φ z).re → R (finiteFramePair z.2) := by
  let p := fun z : Z => finiteFramePair z.2
  have hp : Measurable p := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hi := (hl.integral_planeRectangle σ a c b hu hsum ht hto U hc ho hk hs φ hφ).1
  have hnn (z : Z) : 0 ≤ (planeRectangleTest T K U φ z).re := by
    unfold planeRectangleTest compactOpenFrameTest
    rw [indicator_apply]
    split
    · exact hn z.1
    · exact le_rfl
  have : IsFiniteMeasure (μ.restrict T) := ⟨by rw [restrict_apply_univ]; exact ht.measure_lt_top⟩
  refine ae_of_weightedPair (ρ := μ.restrict T) hp hi hnn ?_ absolutelyContinuous_restrict hac ?_ hr
  · rw [restrict_apply_univ]
    exact (hto.measure_pos μ htn).ne'
  intro V hv
  have hvk : IsCompact (V ∩ K) := hk.inter_left hv.1
  obtain ⟨C,hC⟩ := hl.scale_planeRectangle σ a c b μ U hu hsum hc ho hvk
    (fun _ hy => hs hy.2) x₀ T (fun x hx y hy => h x hx y hy.2) φ hφ
  refine ⟨C, fun W hw => ?_⟩
  have he : (p ⁻¹' (W ×ˢ V)).indicator (planeRectangleTest T K U φ) =
      planeRectangleTest (W ∩ T) (V ∩ K) U φ := by
    funext z
    simp only [planeRectangleTest, compactOpenFrameTest, p, finiteFramePair,
      indicator_apply,mem_inter_iff, mem_preimage,mem_prod]
    simp only [← ite_and,and_assoc,and_left_comm,and_comm]
  rw [← integral_indicator (hp (hw.2.measurableSet.prod hv.2.measurableSet)), he,
    hC _ inter_subset_right (ht.inter_left hw.1) (hw.2.inter hto),measureReal_def,
    measureReal_def,restrict_apply hw.2.measurableSet]

variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

set_option maxHeartbeats 1400000 in
/-- On a rectangle admitting compensation by the last coordinate, every
Haar-almost-everywhere pair property holds on every normalized finite fiber
up to a null set. -/
theorem IsNormalizedFrameFamily.ae_local_pair
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (i : rationalLevels σ) (μ : Measure Bf) [μ.IsAddHaarMeasure]
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hs : K ⊆ U)
    (x₀ : Bf) {T : Set Bf} (ht : IsCompact T) (hto : IsOpen T) (htn : T.Nonempty)
    (hd : ∀ x ∈ T, ∀ y ∈ K, finiteDiagonalTuple σ a c x - finiteDiagonalTuple σ a c x₀ ∈
      finitePlaneLinear σ c y '' (U : Set Bf))
    {R : Bf × Bf → Prop} (hr : ∀ᵐ w ∂μ.prod μ, R w) :
    ∀ᵐ v ∂ν i, v ∈ T ×ˢ K ×ˢ (U : Set Bf) → R (finiteFramePair v) := by
  let : Countable B := (finBasis ℚ B).equivFun.injective.countable
  have hfin (j : rationalLevels σ) : IsFiniteMeasureOnCompacts (ν j) := h.finite_on_compacts σ a c b j
  let ξ := adelicFrameMeasure σ a dx dw dy ν (fun _ => 1)
  have hac : ξ.map (fun z => z.2.2.1) ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hms hz
    rw [Measure.map_apply (show Measurable (fun z : Z => z.2.2.1) from measurable_fst.comp (measurable_snd.comp measurable_snd)) hms,
      measure_eq_zero_iff_ae_notMem]
    simp only [ξ,adelicFrameMeasure, ENNReal.ofReal_one,one_smul,Measure.ae_sum_iff]
    intro j
    have hm : Measurable (finiteFrameMiddle (B := B)) := measurable_fst.comp measurable_snd
    have hj := h.absolutelyContinuous_middle σ a c b ha hσ hdiv j μ hz
    rw [Measure.map_apply hm hms,measure_eq_zero_iff_ae_notMem] at hj
    exact Measure.quasiMeasurePreserving_snd.ae hj
  have hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B) := fun t ht =>
    hdiv _ (fun h => ht (Subtype.ext h))
  have hl := h.kernelLimit σ a c b ha hσ hdiv (m := 1) zero_le_one
  have hp := hasCompactOpenPhaseSums b σ a ha hσ hdiv
  let y : P := (0,0,1)
  obtain ⟨g,-,hg,hg',hn,hg1⟩ := exists_contDiff_tsupport_subset (E := X) (s := Set.univ)
    (x := frameChart σ a i y) (n := ⊤) Filter.univ_mem
  have hg'' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg.comp_left rfl
  let φ : SchwartzMap X ℂ := hg''.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg')
  have he := ae_pair_weight σ a c b hl hu hp μ hac U hc ho hk hs x₀ ht hto htn hd φ hg''
    (fun x => (hn (Set.mem_range_self x)).1) hr
  simp only [adelicFrameMeasure, ENNReal.ofReal_one,one_smul,Measure.ae_sum_iff] at he
  let O := {x | 0 < g x}
  have ho : IsOpen O := isOpen_lt continuous_const hg'.continuous
  have hpos : frameMeasure σ a dx dw dy i O ≠ 0 := by
    rw [frameMeasure,Measure.map_apply (continuous_frameChart σ a i).measurable ho.measurableSet]
    exact ((ho.preimage (continuous_frameChart σ a i)).measure_pos _
      ⟨y, show 0 < g (frameChart σ a i y) by rw [hg1]; norm_num⟩).ne'
  obtain ⟨v,hv,hv'⟩ := exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (he i)))
  filter_upwards [hv'] with w hw
  intro hw'
  apply hw
  rw [planeRectangleTest, compactOpenFrameTest, indicator_of_mem
    (show (v,w) ∈ Prod.snd ⁻¹' (T ×ˢ K ×ˢ (U : Set Bf)) from hw')]
  exact hv

end Langlands.Global.WeilSiegel
