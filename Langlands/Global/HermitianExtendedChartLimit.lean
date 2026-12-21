import Langlands.Global.HermitianExtendedFibers
import Langlands.Global.HermitianExtendedProduct
import Langlands.Global.RowFiberDensity
import Langlands.Global.ChartFiberDensity

/-! # The level kernel on the real unit chart of an extended Hermitian space -/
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
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace
local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "P" => ((ι → A) × θ.realSkew × Aˣ)

/-- A limit for tests with compact support contained in the real unit chart. -/
def IsPlaneChartKernelLimit (ξ : Measure Z) (m : ℂ) : Prop :=
  ∃ k : LevelNeighborhood r → RowVector ℚ r → ℂ, IsLevelApproximation atBot k ∧
    ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ {z | IsUnit z.1.2.1} →
      Integrable f ξ ∧
      Tendsto (fun i => m * planeKernelIntegral e θ c b f (k i)) atBot (𝓝 (∫ x, f x ∂ξ))

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i)

private theorem join_plane_level_tuples (t : rationalLevels θ) :
    joinRow r ((fun i => algebraMap ℚ ℝ (levelTraceCoordinates θ b t i)), finiteRationalTuple θ b t) =
      ratRow ℚ r (rationalRow r (levelTraceCoordinates θ b t)) := by
  ext i j
  exact joinAdele_rational (levelTraceCoordinates θ b t j)

variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (ν : (Fin r → FiniteAdeles ℚ) → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    [∀ y, IsFiniteMeasureOnCompacts (ν y)] [∀ y, SFinite (ν y)]

local notation "Ξ" => (fun t => Measure.prod (realPlaneMeasure θ c dx dw dy t) (ν (finiteRationalTuple θ b t)))
local notation "e₀" => (Equiv.trans (LinearEquiv.toEquiv (levelTraceCoordinates θ b)) (rationalRow r))
local notation "dp" => (dx.prod (dw.prod dy))

include hc in
private theorem hasPlaneRowTestDensity {dt : Measure A} [dt.IsAddHaarMeasure]
    {dv : Measure V} [dv.IsAddHaarMeasure]
    {μ : Measure Xf} [μ.IsAddHaarMeasure] {ρ : Measure Y} [ρ.IsAddHaarMeasure]
    (hj : MeasurePreserving (realPlaneLevelChart θ c b) (dv.prod dp) (dx.prod (dt.prod dt)))
    (hμ : (dx.prod (dt.prod dt)).prod μ = planeHaar e)
    (hρ : MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r))
    (hd : HasContinuousFiberDensity (finitePlaneLevelTuple θ c b) μ ρ ν)
    (f : Z → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (hu : tsupport f ⊆ {z | IsUnit z.1.2.1}) :
    HasRowTestDensity (planeHaar e) (planeLevelRow θ c b) Ξ e₀ f := by
  let q₀ : X → V := fun x => traceLevelTuple θ b ℝ (planeValueOver θ c ℝ x)
  have hq₀ : Continuous q₀ := (traceLevelLinear θ b ℝ).continuous_of_finiteDimensional.comp
    (continuous_planeValueOver θ c ℝ)
  have hq := continuous_finitePlaneLevelTuple θ c b
  have hp := isCompact_preimage_realPlaneLevelChart θ c hc b (hs.isCompact.image continuous_fst)
    (by rintro _ ⟨z,hz,rfl⟩; exact hu hz)
  obtain ⟨hDc,hDs,hD⟩ := hd.chart (realPlaneLevelChart θ c b) dp ν f (continuous_realPlaneLevelChart θ c b)
    hj q₀ hq₀ (realPlaneLevelChart_trace θ c hc b) hq hf hs hp
  let D := chartFiberDensity (realPlaneLevelChart θ c b) dp ν f
  refine ⟨D ∘ (joinRow r).symm, hDc.comp (joinRow r).symm.continuous,
    hDs.comp_homeomorph (joinRow r).symm.toHomeomorph, ?_, ?_⟩
  · intro t
    change D ((joinRow r).symm (ratRow ℚ r (rationalRow r (levelTraceCoordinates θ b t)))) = _
    rw [← join_plane_level_tuples, (joinRow r).symm_apply_apply]
    simp only [D, chartFiberDensity, realPlaneLevelChart_rational, realPlaneMeasure]
  · intro k hk
    rw [← hμ, ← hρ.map_eq, integral_map (f := fun v => (D ∘ (joinRow r).symm) v * k v) hρ.measurable.aemeasurable
      ((hDc.comp (joinRow r).symm.continuous).mul hk).aestronglyMeasurable]
    refine (hD (k ∘ joinRow r) (hk.comp (joinRow r).continuous)).trans ?_
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [D, Function.comp_apply,
      (joinRow r).symm_apply_apply])

include hc in
theorem integrable_realPlaneMeasure_prod (t : rationalLevels θ) (f : Z → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (hu : tsupport f ⊆ {z | IsUnit z.1.2.1}) :
    Integrable f (Ξ t) := by
  let g : P × Xf → Z := Prod.map (realPlaneChart θ c t) id
  have hg : Continuous g := (continuous_realPlaneChart θ c t).prodMap continuous_id'
  have hm : MeasurePreserving g (Measure.prod dp (ν (finiteRationalTuple θ b t))) (Ξ t) :=
    (show MeasurePreserving (realPlaneChart θ c t) dp (realPlaneMeasure θ c dx dw dy t) from
      ⟨(continuous_realPlaneChart θ c t).measurable,rfl⟩).prod (MeasurePreserving.id _)
  rw [← hm.map_eq]
  apply (integrable_map_measure hf.aestronglyMeasurable hg.measurable.aemeasurable).mpr
  apply (hf.comp hg).integrable_of_hasCompactSupport
  have hp := isCompact_preimage_realPlaneChart θ c hc t (hs.isCompact.image continuous_fst)
    (by rintro _ ⟨z,hz,rfl⟩; exact hu hz)
  apply HasCompactSupport.of_support_subset_isCompact (hp.prod (hs.isCompact.image continuous_snd))
  intro z hz
  have h : g z ∈ tsupport f := subset_tsupport _ hz
  exact ⟨⟨g z,h,rfl⟩,⟨g z,h,rfl⟩⟩

include hc in
/-- The product of the real chart and the continuous finite fibers, summed over
rational levels with a common weight, gives the kernel limit on the chart. -/
theorem IsNormalizedPlaneFamily.chartKernelLimit {ν₀ : rationalLevels θ → Measure Xf}
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν₀) {m : ℝ} (hm : 0 ≤ m) :
    IsPlaneChartKernelLimit e θ c b (adelicPlaneMeasure θ c dx dw dy ν₀ (fun _ => m)) m := by
  obtain ⟨dt,dv,μ,ρ,ξ,hdt,hdv,hμ₀,hρ₀,hj,hμ,hρ,hξ,hd,rfl⟩ := h
  have : Countable D := (Module.finBasis ℚ D).equivFun.injective.countable
  obtain ⟨k,hk⟩ := exists_levelApproximation (r := r)
  refine ⟨k,hk,?_⟩
  intro f hf hs hu
  let g : Z → ℂ := fun z => ‖f z‖
  have hg : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro z hz
    exact fun h => hz (by simp [g,h])
  have hgs : HasCompactSupport g := hs.isCompact.of_isClosed_subset isClosed_closure hg
  have h := hasPlaneRowTestDensity e θ c b hc dx dw dy ξ hj hμ hρ hd
  exact (h f hf hs hu).tendsto_sum (h g (Complex.continuous_ofReal.comp hf.norm) hgs (hg.trans hu))
    (fun t => integrable_realPlaneMeasure_prod θ c b hc dx dw dy ξ t f hf hs hu) hk hm

end Langlands.Global.WeilSiegel
