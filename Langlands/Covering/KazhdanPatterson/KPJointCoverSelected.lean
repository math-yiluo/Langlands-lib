import Langlands.Covering.KazhdanPatterson.KPJointCoverIntegral

/-! # From selected tests to the normalized global covering operator -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2BoundedAction hν
local notation "Y" => kpFiniteAdelicCover D
local notation "W" => {v : FinitePlace K // v ∉ V}
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "M" => C.jointCoverBase hν
local instance : CompleteSpace M := (C.jointCoverBase_closed hν).completeSpace_coe
open scoped NNReal
open JacquetLanglands Langlands.Covering.GenuineAutomorphic
local notation "P" => (M).starProjection

/-- Retain only the genuine discrete input to a global covering operator. -/
def jointCoverDiscrete (L : H →L[ℂ] H) : H →L[ℂ] H := L * P

variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
    (φ : kpPureArchimedeanSubgroup C.datum → ℂ) (hφ : Integrable φ β)
local notation "B" => C.genuineArchKernel hν β φ hφ

theorem genuineArchKernel_finite (y : Y) : Commute B (R y.val) := by
  symm
  unfold genuineArchKernel
  apply integratedIsometricAction_comm
  intro z
  exact ((kpCommute_archimedean_finite D z.val y.val z.property y.property).symm.map R).eq

theorem genuineArchKernel_discrete : P * B * P = B * P := by
  have hp : Commute P B := by
    unfold genuineArchKernel
    apply integratedIsometricAction_comm
    intro z
    exact ContinuousLinearMap.ext fun x => starProjection_map_comm π
      (fun g y => (kpL2RightTranslate ν hν g).norm_map y) (Q := M) (C.jointCoverBase_map hν) z.val x
  have hi : P * P = P := ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.mpr ((M).starProjection_apply_mem x)
  rw [hp.eq, mul_assoc, hi]

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]

local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((σ) v) (S v)
local notation "c" => (C.jointCoverMass V hv hV S η m : ℂ)
local notation "hc" => fun v : V => C.continuous_twisted_orbit v.val (S v) ν hν hfin
local notation "F" => fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion
variable [β.IsHaarMeasure]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
    {he : Even n} (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
    (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
    (ha : Integrable (jointTransfer T a) β)
local notation "d" => C.jointCoverScale α μ β η

/-- Conversion of the selected local product to the split-normalized convolution. -/
def jointCoverNormalization : ℂ := c / d

theorem jointCoverNormalization_ne_zero : C.jointCoverNormalization V β hv hV S η m α μ ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr (C.jointCoverMass_pos V hv hV S η m).ne')
    (C.jointCoverScale_ne_zero α μ β η)

local notation "A₀" => C.genuineArchKernel hν β (jointTransfer T a) ha

theorem jointCoverOperator_selected (f : ∀ v : V, SchwartzBruhat ((F) v)) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ u : ∀ v : V, SchwartzBruhat ((G) v),
    let t := kpJointFiniteCover C V (fun v => u v)
    kpJointFiniteData C (kpJointFiniteLinear V (fun v => f v)) t →
    ∀ (hk : Continuous (kpJointFullCoverTest T a t)) (hK : HasCompactSupport (kpJointFullCoverTest T a t)),
    kpDiscreteTestProduct («G» := G) hν m j hc
      (kpGenuineOutsideCompression hν C.ε.val j₀ (C.outsideLevel V hv) A₀) u =
    C.jointCoverNormalization V β hv hV S η m α μ •
      C.jointCoverDiscrete hν (C.jointCoverOperator hν α μ hk hK) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  intro u t h hk hK
  have hs := kpJointFiniteSchwartz_of_selected C V hv S f u
  have ht := ((kpJointFiniteUnits.selected C V (fun v => f v) (fun v => u v)).tensors h hs).2
  have hb : Integrable (finiteCoverTensor D C.ε.val⁻¹ t) η := ht.1.continuous.integrable_of_hasCompactSupport ht.2
  have hh := jointCoverOperator.product C hν α μ hk hK β η h ha hb
  rw [jointCoverDiscrete, hh, smul_mul_assoc, jointCoverNormalization, smul_smul,
    div_mul_cancel₀ _ (C.jointCoverScale_ne_zero α μ β η), mul_assoc]
  ext1 x
  have hx := C.jointCoverProduct_finite hν V hv hV S η m f A₀
    (C.genuineArchKernel_finite hν β (jointTransfer T a) ha) x u h
  rw [C.genuineArchKernel_discrete hν β (jointTransfer T a) ha] at hx
  exact hx

end Langlands.KazhdanPatterson.KPTraceCoverData
