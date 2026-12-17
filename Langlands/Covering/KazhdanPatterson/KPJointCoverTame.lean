import Langlands.Covering.KazhdanPatterson.KPJointCoverSelected
import Langlands.Covering.KazhdanPatterson.KPJointStandardWord

/-! # Tame covering words on the global convolution -/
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
    {V : Finset (FinitePlace K)}
local notation "H" => Lp ℂ 2 ν
open KPArchRadial BaseChange Correspondence Unramified JacquetLanglands
open NumberField hiding FinitePlace InfinitePlace
open scoped NNReal
open private factor_coord from Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
variable (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
local notation "W" => {v // v ∉ V}
local notation "Fv" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "σ" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ
local notation "G" => fun w : W => ((σ) w).Extension
local notation "S" => fun w : W => C.tameSplit w.val (hv w)
local notation "B" => fun v : FinitePlace K => ((D).localCocycle (.inl v)).Extension
local notation "U" => fun w : W => kpLiftOpenSubgroup ((σ) w) ((S) w)
local notation "hU" => fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
local notation "J" => fun w : W => ⇑(C.traceLocalEquiv w.val)
local notation "j" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "ϖ" => fun w : W => (LocalFieldData.ofInstances ((Fv) w)).uniformizerUnit
local notation "hc" => fun w : W => C.continuous_twisted_orbit w.val ((S) w) ν hν hfin
local notation "t₀" => fun w : W => ((S) w).topology
local notation "tg₀" => fun w : W => ((S) w).isTopologicalGroup
local notation "t₂₀" => fun w : W => by
  have := LocalFieldTopology.generalLinear_t2Space ((Fv) w) 2
  exact ((S) w).t2Space

/-- Outside Haar measures used by the genuine level trace, in the tame splittings. -/
def jointTameHaar (w : W) :
    letI := ((S) w).topology
    letI : MeasurableSpace ((G) w) := borel _
    Measure ((G) w) :=
  letI := ((S) w).topology
  letI := ((S) w).isTopologicalGroup
  letI := LocalFieldTopology.generalLinear_t2Space ((Fv) w) 2
  letI := ((S) w).t2Space
  letI := ((S) w).locallyCompactSpace
  letI : MeasurableSpace ((G) w) := borel _
  letI : BorelSpace ((G) w) := ⟨rfl⟩
  Measure.haar

theorem jointTameHaar_isHaar (w : W) :
    letI := ((S) w).topology
    letI : MeasurableSpace ((G) w) := borel _
    (C.jointTameHaar hv w).IsHaarMeasure := by
  let := ((S) w).topology
  have := ((S) w).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space ((Fv) w) 2
  have := ((S) w).t2Space
  have := ((S) w).locallyCompactSpace
  let : MeasurableSpace ((G) w) := borel _
  have : BorelSpace ((G) w) := ⟨rfl⟩
  unfold jointTameHaar
  infer_instance

local notation "m" => C.jointTameHaar hv
local notation "hm" => C.jointTameHaar_isHaar hv
local notation "F" => fun w : W => kpCoverStandardTest ((σ) w) (m w) ((U) w) ((hU) w) ((ϖ) w)
variable (l : List ({v // v ∉ V} × Fin 3 × Bool))

/-- Insert the ordered outside word in the finite covering factors. -/
def jointTameTest (u : ∀ v, (B) v → ℂ) : ∀ v, (B) v → ℂ :=
  C.jointStandardWord hv m hm l u

/-- Action of the same ordered letters on the full automorphic quotient. -/
def jointTameOperator : H →L[ℂ] H := by
  let t : ∀ w, TopologicalSpace ((G) w) := t₀
  let tg : ∀ w, IsTopologicalGroup ((G) w) := tg₀
  let t₂ : ∀ w, T2Space ((G) w) := t₂₀
  let ms : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  let bs : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  let h : ∀ w, (m w).IsHaarMeasure := hm
  let sc : ∀ w, SecondCountableTopology ((G) w) := fun w => localSplit_secondCountableTopology _ ((S) w)
  let lc : ∀ w, LocallyCompactSpace ((G) w) := fun w => ((S) w).locallyCompactSpace
  exact kpDiscreteWordOperator («G» := G) («m» := 1) hν m j hc U hU F l

variable {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}

theorem jointTameTest_units (h : kpJointFiniteUnits C f u) :
    kpJointFiniteUnits C (kpJointWordLinear l f) (C.jointTameTest hv l u) := by
  let t : ∀ w, TopologicalSpace ((G) w) := t₀
  have tg : ∀ w, IsTopologicalGroup ((G) w) := tg₀
  have t₂ : ∀ w, T2Space ((G) w) := t₂₀
  let ms : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  have bs : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  have hμ : ∀ w, (m w).IsHaarMeasure := hm
  let R := (l.map fun a => a.1.val).toFinset
  filter_upwards [h, R.finite_toSet.eventually_cofinite_notMem] with v hv' hr
  have e := kpJointWord_away C («G» := G) m U hU F J l f u v (fun a ha e =>
    hr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, e.symm⟩)))
  exact ⟨e.1.trans hv'.1, e.2.trans hv'.2⟩

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
    {he : Even n} {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    (hk : Continuous (kpJointFullCoverTest T a u)) (hK : HasCompactSupport (kpJointFullCoverTest T a u))
local notation "kₗ" => kpJointFullCoverTest T a (C.jointTameTest hv l u)

theorem jointTameOperator_word (h : kpJointFiniteData C f u)
    (hk' : Continuous kₗ) (hK' : HasCompactSupport kₗ) :
    C.jointTameOperator hν hv l * C.jointCoverOperator hν α μ hk hK =
      C.jointCoverOperator hν α μ hk' hK' := by
  let t : ∀ w, TopologicalSpace ((G) w) := t₀
  have tg : ∀ w, IsTopologicalGroup ((G) w) := tg₀
  have t₂ : ∀ w, T2Space ((G) w) := t₂₀
  let ms : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  have bs : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  have hμ : ∀ w, (m w).IsHaarMeasure := hm
  have sc : ∀ w, SecondCountableTopology ((G) w) := fun w => localSplit_secondCountableTopology _ ((S) w)
  have lc : ∀ w, LocallyCompactSpace ((G) w) := fun w => ((S) w).locallyCompactSpace
  have hj (w : W) : ⇑((j) w) = (D).localEmbedding (.inl w.val) ∘ (J) w := by
    funext y
    exact (factor_coord (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ) ((D).localEmbedding (.inl w.val))
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceAdelicEmbedding_apply hζ 0 C.hc C.ρ C.hJ C.s C.hs w.val) y).symm
  have ht (w : W) : Continuous ((j) w) := by
    let := C.topology
    rw [hj]
    exact ((D).continuous_localEmbedding C.levels _).comp (C.traceLocalHomeomorph w.val ((S) w)).symm.continuous
  ext1 x
  exact (jointCoverOperator.word C hν α μ hk hK («G» := G) m U hU F J j ht hj hc h l x).symm

end Langlands.KazhdanPatterson.KPTraceCoverData
