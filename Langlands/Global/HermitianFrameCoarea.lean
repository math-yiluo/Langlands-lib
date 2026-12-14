import Langlands.Global.RowFiberDensity
import Langlands.Global.ChartFiberDensity
import Langlands.Global.HermitianRealCoarea
import Langlands.Global.HermitianUnitChart

/-! # Hermitian level densities on the real unit chart -/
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
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "P" => (A × σ.realSkew × Aˣ)
local notation "X" => (A × A × A)

/-- The finite component of the level map in trace coordinates. -/
def finiteLevelTuple (x : Xf) : Y := traceLevelTuple σ c Af (finiteFrameValue σ a x)

variable [IsSimpleRing B]

/-- Finite coordinates of the level associated to a rational symmetric element. -/
def finiteRationalTuple (t : rationalLevels σ) : Y :=
  fun i => algebraMap ℚ Af (levelTraceCoordinates σ c t i)

private theorem join_level_tuples (t : rationalLevels σ) :
    joinRow r ((fun i => algebraMap ℚ ℝ (levelTraceCoordinates σ c t i)), finiteRationalTuple σ c t) =
      ratRow ℚ r (rationalRow r (levelTraceCoordinates σ c t)) := by
  ext i j
  exact joinAdele_rational (levelTraceCoordinates σ c t j)

variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (ν : (Fin r → FiniteAdeles ℚ) → Measure ((FiniteAdeles ℚ ⊗[ℚ] B) ×
      (FiniteAdeles ℚ ⊗[ℚ] B) × (FiniteAdeles ℚ ⊗[ℚ] B)))
    [∀ y, IsFiniteMeasureOnCompacts (ν y)] [∀ y, SFinite (ν y)]

local notation "Ξ" => (fun t => Measure.prod (frameMeasure σ a dx dw dy t) (ν (finiteRationalTuple σ c t)))
local notation "e₀" => (Equiv.trans (LinearEquiv.toEquiv (levelTraceCoordinates σ c)) (rationalRow r))
local notation "dp" => (dx.prod (dw.prod dy))

set_option maxHeartbeats 1000000 in
theorem hasRowTestDensity_of_finite {dv : Measure V} [dv.IsAddHaarMeasure]
    {μ : Measure Xf} [μ.IsAddHaarMeasure] {ρ : Measure Y} [ρ.IsAddHaarMeasure]
    (hj : MeasurePreserving (realLevelChart σ a c) (dv.prod dp) (dx.prod (dx.prod dx)))
    (hμ : (dx.prod (dx.prod dx)).prod μ = frameHaar b)
    (hρ : MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r))
    (hd : HasContinuousFiberDensity (finiteLevelTuple σ a c) μ ρ ν)
    (f : Z → ℂ) (hc : Continuous f) (hs : HasCompactSupport f)
    (hu : tsupport f ⊆ {z | IsUnit z.1.2.1}) :
    HasRowTestDensity (frameHaar b) (frameLevelRow σ c a) Ξ e₀ f := by
  let q₀ : X → V := fun x => traceLevelTuple σ c ℝ (realFrameValue σ a x)
  have hq₀ : Continuous q₀ := (traceLevelLinear σ c ℝ).continuous_of_finiteDimensional.comp
    (realFrameValue_smooth σ a).continuous
  have hq : Continuous (finiteLevelTuple σ a c) :=
    (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ c Af)).comp
      (continuous_finiteFrameValue σ a)
  have hp := isCompact_preimage_realLevelChart σ a c (hs.isCompact.image continuous_fst)
    (by rintro _ ⟨z,hz,rfl⟩; exact hu hz)
  obtain ⟨hDc,hDs,hD⟩ := hd.chart (realLevelChart σ a c) dp ν f (continuous_realLevelChart σ a c)
    hj q₀ hq₀ (realLevelChart_trace σ a c) hq hc hs hp
  let D := chartFiberDensity (realLevelChart σ a c) dp ν f
  refine ⟨D ∘ (joinRow r).symm, hDc.comp (joinRow r).symm.continuous,
    hDs.comp_homeomorph (joinRow r).symm.toHomeomorph, ?_, ?_⟩
  · intro t
    change D ((joinRow r).symm (ratRow ℚ r (rationalRow r (levelTraceCoordinates σ c t)))) = _
    rw [← join_level_tuples, (joinRow r).symm_apply_apply]
    simp only [D, chartFiberDensity, realLevelChart_rational, frameMeasure]
  · intro k hk
    rw [← hμ, ← hρ.map_eq, integral_map (f := fun v => (D ∘ (joinRow r).symm) v * k v) hρ.measurable.aemeasurable
      ((hDc.comp (joinRow r).symm.continuous).mul hk).aestronglyMeasurable]
    refine (hD (k ∘ joinRow r) (hk.comp (joinRow r).continuous)).trans ?_
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [D, Function.comp_apply,
      (joinRow r).symm_apply_apply])

set_option maxHeartbeats 600000 in
theorem integrable_frameMeasure_prod (t : rationalLevels σ) (f : Z → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f) (hu : tsupport f ⊆ {z | IsUnit z.1.2.1}) :
    Integrable f (Ξ t) := by
  let g : P × Xf → Z := Prod.map (frameChart σ a t) id
  have hg : Continuous g := (continuous_frameChart σ a t).prodMap continuous_id'
  have hm : MeasurePreserving g (Measure.prod dp (ν (finiteRationalTuple σ c t))) (Ξ t) :=
    (show MeasurePreserving (frameChart σ a t) dp (frameMeasure σ a dx dw dy t) from
      ⟨(continuous_frameChart σ a t).measurable,rfl⟩).prod (MeasurePreserving.id _)
  rw [← hm.map_eq]
  apply (integrable_map_measure hc.aestronglyMeasurable hg.measurable.aemeasurable).mpr
  apply (hc.comp hg).integrable_of_hasCompactSupport
  have hp := isCompact_preimage_frameChart σ a t (hs.isCompact.image continuous_fst)
    (by rintro _ ⟨z,hz,rfl⟩; exact hu hz)
  apply HasCompactSupport.of_support_subset_isCompact (hp.prod (hs.isCompact.image continuous_snd))
  intro z hz
  have h : g z ∈ tsupport f := subset_tsupport _ hz
  exact ⟨⟨g z,h,rfl⟩,⟨g z,h,rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- On the real unit chart, a continuous disintegration at the finite places
gives the geometric kernel limit with a common nonnegative weight. -/
theorem unitChartKernelLimit_of_finite {dv : Measure V} [dv.IsAddHaarMeasure]
    {μ : Measure Xf} [μ.IsAddHaarMeasure] {ρ : Measure Y} [ρ.IsAddHaarMeasure]
    (hj : MeasurePreserving (realLevelChart σ a c) (dv.prod dp) (dx.prod (dx.prod dx)))
    (hμ : (dx.prod (dx.prod dx)).prod μ = frameHaar b)
    (hρ : MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r))
    (hd : HasContinuousFiberDensity (finiteLevelTuple σ a c) μ ρ ν)
    {m : ℝ} (hm : 0 ≤ m) :
    IsUnitChartKernelLimit σ a c b
      (adelicFrameMeasure σ a dx dw dy (ν ∘ finiteRationalTuple σ c) (fun _ => m)) m := by
  have : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  obtain ⟨k,hk⟩ := exists_levelApproximation (r := r)
  refine ⟨k,hk,?_⟩
  intro f hc hs hu
  let g : Z → ℂ := fun z => ‖f z‖
  have hg : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro z hz
    exact fun h => hz (by simp [g,h])
  have hgs : HasCompactSupport g := hs.isCompact.of_isClosed_subset isClosed_closure hg
  have h := hasRowTestDensity_of_finite σ a c b dx dw dy ν hj hμ hρ hd
  exact (h f hc hs hu).tendsto_sum (h g (Complex.continuous_ofReal.comp hc.norm) hgs (hg.trans hu))
    (fun t => integrable_frameMeasure_prod σ a c dx dw dy ν t f hc hs hu) hk hm

end Langlands.Global.WeilSiegel
