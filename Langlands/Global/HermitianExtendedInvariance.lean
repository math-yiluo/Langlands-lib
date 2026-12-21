import Langlands.Global.HermitianExtendedKernelLimit
import Langlands.Global.HermitianNonzeroFiber

/-! # Nonzero invariant measures on individual plane fibers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter _root_.Topology
variable {r : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace F :=
  (planeCoefficientCoordinates (D := D) Af).symm.totallyDisconnectedSpace
local notation "Y" => (Fin r → Af)
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology

/-- The product of the real chart measure and the finite measure at a single
rational level. -/
def adelicPlaneFiber (dx : Measure (ι → A)) (dw : Measure θ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels θ → Measure Xf) (i : rationalLevels θ) : Measure Z :=
  (realPlaneMeasure θ c dx dw dy i).prod (ν i)

omit [Module.Finite ℚ D] in
private theorem plane_tuple_shift (x : ι → F) (y z t : F) :
    finitePlaneLevelTuple θ c b (x,y,t+z) = finitePlaneLevelTuple θ c b (x,y,z) +
      finitePlaneLinear θ b y t := by
  change traceLevelLinear θ b Af (planeValueOver θ c Af _) =
    traceLevelLinear θ b Af (planeValueOver θ c Af _) + _
  simp only [planeValueOver, extendedFramePair, finitePlaneLinear_apply, map_add, mul_add, add_mul]
  abel

/-- The finite tuple map with the last input separated from its two parameters. -/
def lastPlaneVariableTuple : ((ι → F) × F) × F → Y :=
  finitePlaneLevelTuple θ c b ∘ Homeomorph.prodAssoc _ _ _

variable [IsSimpleRing D]

/-- The finite tuple map has a local positive lower bound at every tuple. -/
theorem hasPositiveBoxBound_finitePlaneLevelTuple (hσ : θ.IsSecondKind)
    (hdiv : ∀ u : D, u ≠ 0 → IsUnit u) (η : Measure Xf) [η.IsAddHaarMeasure]
    (ρ : Measure Y) [ρ.IsAddHaarMeasure] : HasPositiveBoxBound (finitePlaneLevelTuple θ c b) η ρ := by
  let η₀ : Measure (ι → F) := addHaar
  let : η₀.IsAddHaarMeasure := inferInstanceAs (addHaar (G := ι → F)).IsAddHaarMeasure
  let μ : Measure F := addHaar
  let : μ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := F)).IsAddHaarMeasure
  let : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (η₀.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let e : ((ι → F) × F) × F ≃ₜ Xf := Homeomorph.prodAssoc _ _ _
  have he : ((η₀.prod μ).prod μ).map e = η₀.prod (μ.prod μ) :=
    (measurePreserving_prodAssoc η₀ μ μ).map_eq
  rw [isAddLeftInvariant_eq_smul η (η₀.prod (μ.prod μ))]
  apply HasPositiveBoxBound.smul _ (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  rw [← he]
  apply HasPositiveBoxBound.map e (continuous_finitePlaneLevelTuple θ c b)
  change HasPositiveBoxBound (lastPlaneVariableTuple θ c b) _ _
  apply hasPositiveBoxBound_of_translations _ _ _ _ ((continuous_finitePlaneLevelTuple θ c b).comp e.continuous)
  have H := ae_finitePlaneLinear_section θ b hσ hdiv μ
  filter_upwards [(quasiMeasurePreserving_snd (μ := η₀) (ν := μ)).ae H] with p hp
  obtain ⟨S,hs⟩ := hp
  refine ⟨S,IsModuleTopology.continuous_of_linearMap S,fun w z => ?_⟩
  exact (plane_tuple_shift θ c b p.1 p.2 z (S w)).trans (congrArg (_ + ·) (hs w))

variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}


theorem IsNormalizedPlaneFamily.ne_zero (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (hσ : θ.IsSecondKind) (hdiv : ∀ u : D, u ≠ 0 → IsUnit u) (i : rationalLevels θ) : ν i ≠ 0 := by
  obtain ⟨_,_,η,ρ,ξ,_,_,hη,hρ,_,_,_,_,hd,rfl⟩ := h
  exact (hasPositiveBoxBound_finitePlaneLevelTuple θ c b hσ hdiv η ρ).ne_zero
    (continuous_finitePlaneLevelTuple θ c b) hd (finiteRationalTuple θ b i)

private theorem prod_nonzero {W₁ W₂ : Type*} [MeasurableSpace W₁] [MeasurableSpace W₂]
    {μ : Measure W₁} {ρ : Measure W₂} [SFinite ρ] (hμ : μ ≠ 0) (hρ : ρ ≠ 0) : μ.prod ρ ≠ 0 := by
  rw [ne_eq, ← measure_univ_eq_zero, ← univ_prod_univ, prod_prod]
  exact mul_ne_zero (measure_univ_eq_zero.not.mpr hμ) (measure_univ_eq_zero.not.mpr hρ)

/-- The real chart and the finite fiber both contribute nonzero measures. -/
theorem IsNormalizedPlaneFamily.adelic_ne_zero [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (hσ : θ.IsSecondKind) (hdiv : ∀ u : D, u ≠ 0 → IsUnit u) (i : rationalLevels θ) :
    adelicPlaneFiber θ c dx dw dy ν i ≠ 0 := by
  have := h.finite_on_compacts e θ c b i
  apply prod_nonzero _ (h.ne_zero e θ c b hσ hdiv i)
  apply (Measure.map_ne_zero_iff (continuous_realPlaneChart θ c i).measurable.aemeasurable).mpr
  exact prod_nonzero (NeZero.ne dx) (prod_nonzero (NeZero.ne dw) (NeZero.ne dy))


variable (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))

local notation "G" => adelicPlaneIsometries θ c
omit [IsSimpleRing D] in
theorem planeLevelRow_action (g : G) (z : Z) :
    planeLevelRow θ c b (adelicPlaneAction θ c g z) = planeLevelRow θ c b z := by
  have h₁ : planeValueOver θ c ℝ (adelicPlaneAction θ c g z).1 = planeValueOver θ c ℝ z.1 :=
    (g.1⁻¹).property z.1 z.1
  have h₂ : planeValueOver θ c Af (adelicPlaneAction θ c g z).2 = planeValueOver θ c Af z.2 :=
    (g.2⁻¹).property z.2 z.2
  rw [planeLevelRow, h₁, h₂, planeLevelRow]

include hc hu in
/-- Isometries preserve the limit because they preserve both Haar measure and
the level coordinates of each kernel. -/
theorem IsPlaneKernelLimit.measurePreserving {ξ : Measure Z} {m : ℂ}
    (hl : IsPlaneKernelLimit e θ c b ξ m) (g : G) :
    MeasurePreserving (adelicPlaneAction θ c g) ξ ξ := by
  obtain ⟨k,_,ht⟩ := hl
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  let T := (adelicPlaneAction θ c g).toHomeomorph
  have hm := measurePreserving_adelicPlaneAction e θ c hc hu g
  have he (z : Z) : planeLevelRow θ c b (T z) = planeLevelRow θ c b z := planeLevelRow_action θ c b g z
  refine measurePreserving_of_testLimit ξ (l := atBot)
    (fun i f => m * planeKernelIntegral e θ c b f (k i)) T ht ?_
  intro i f
  congr 1
  let v := fun x => f x * periodization ℚ r (k i) (planeLevelRow θ c b x)
  have heq := T.isClosedEmbedding.measurableEmbedding.integral_map (μ := planeHaar e) v
  have hmap : (planeHaar e).map T = planeHaar e := hm.map_eq
  simp only [hmap, v, he] at heq
  exact heq.symm

include hc in
/-- The finite component alone singles out the rational value in the orbit sum. -/
theorem IsNormalizedPlaneFamily.restrict_level (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) :
    (adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1)).restrict
      {z : Z | planeValueOver θ c Af z.2 = finiteLevel θ i} =
      adelicPlaneFiber θ c dx dw dy ν i := by
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts e θ c b
  let S := {z : Z | planeValueOver θ c Af z.2 = finiteLevel θ i}
  have hs : MeasurableSet S := (isClosed_eq ((continuous_planeValueOver θ c Af).comp continuous_snd)
    continuous_const).measurableSet
  let M := fun j => (realPlaneMeasure θ c dx dw dy j).prod (ν j)
  have hm (j) : ∀ᵐ z ∂M j, planeValueOver θ c Af z.2 = finiteLevel θ j :=
    Measure.quasiMeasurePreserving_snd.ae (h.ae_level e θ c b hc j)
  simp only [adelicPlaneMeasure, ENNReal.ofReal_one, one_smul]
  change (Measure.sum M).restrict S = M i
  rw [Measure.restrict_sum _ hs]
  ext E hA
  rw [Measure.sum_apply _ hA, tsum_eq_single i]
  · rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂M i, z ∈ S from hm i)]
  · intro j hji
    have hz : (M j).restrict S = 0 := by
      apply Measure.restrict_eq_zero.mpr
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hm j] with z hz
      exact fun he => hji (finiteLevel_injective θ (hz.symm.trans he))
    simp [hz]

variable [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

variable [Nonempty ι] (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hc hu hθ hd in
/-- Each rational level has finite measure on compact sets, including sets
that meet the boundary of the real unit chart. -/
theorem IsNormalizedPlaneFamily.finite_fiber (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) : IsFiniteMeasureOnCompacts (adelicPlaneFiber θ c dx dw dy ν i) := by
  obtain ⟨_,_,ht⟩ := h.kernelLimit e θ c b hc hu hθ hd (m := 1) zero_le_one
  have := finiteOnCompacts_of_test_integrable (adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1))
    (fun f hf hs => (ht f hf hs).1)
  rw [← h.restrict_level e θ c b hc i]
  infer_instance

include hc hu hθ hd in
theorem IsNormalizedPlaneFamily.finite_real (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) : IsFiniteMeasureOnCompacts (realPlaneMeasure θ c dx dw dy i) := by
  have := h.finite_on_compacts e θ c b i
  have := h.finite_fiber e θ c b hc hu hθ hd i
  obtain ⟨x,hx⟩ := Measure.nonempty_support (h.ne_zero e θ c b hθ hd i)
  obtain ⟨U,hU,ho,hxU⟩ := exists_compact_open_plane_subgroup (isCompact_singleton (x := x))
  have hp := (Measure.mem_support_iff_forall x).mp hx U (ho.mem_nhds (hxU rfl))
  constructor
  intro K hK
  have hf := (hK.prod hU).measure_lt_top (μ := adelicPlaneFiber θ c dx dw dy ν i)
  rw [adelicPlaneFiber, Measure.prod_prod] at hf
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [he, ENNReal.top_mul hp.ne'] at hf
  exact lt_irrefl _ hf

include hc hu hθ hd in
/-- Invariance of the product at every rational level, including zero. -/
theorem IsNormalizedPlaneFamily.measurePreserving (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) (g : G) :
    MeasurePreserving (adelicPlaneAction θ c g) (adelicPlaneFiber θ c dx dw dy ν i)
      (adelicPlaneFiber θ c dx dw dy ν i) := by
  have hl := h.kernelLimit e θ c b hc hu hθ hd (m := 1) zero_le_one
  have hm := hl.measurePreserving e θ c b hc hu g
  let S := {z : Z | planeValueOver θ c Af z.2 = finiteLevel θ i}
  have hs : MeasurableSet S := (isClosed_eq ((continuous_planeValueOver θ c Af).comp continuous_snd)
    continuous_const).measurableSet
  have he : (adelicPlaneAction θ c g) ⁻¹' S = S := by
    ext z
    have hv : planeValueOver θ c Af (adelicPlaneAction θ c g z).2 = planeValueOver θ c Af z.2 :=
      (g.2⁻¹).property z.2 z.2
    change planeValueOver θ c Af (adelicPlaneAction θ c g z).2 = _ ↔ planeValueOver θ c Af z.2 = _
    rw [hv]
  have hr := Measure.restrict_map (μ := adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1))
    hm.measurable hs
  rw [hm.map_eq, he] at hr
  rw [← h.restrict_level e θ c b hc i]
  exact ⟨hm.measurable,hr.symm⟩

end Langlands.Global.WeilSiegel
