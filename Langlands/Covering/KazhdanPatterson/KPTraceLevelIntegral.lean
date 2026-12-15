import Langlands.Covering.KazhdanPatterson.KPSplitLevelIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceJointLevel
import Langlands.Covering.KazhdanPatterson.KPTraceCoverHaar
import Langlands.Covering.CentralCoverConvolutionApproximation
import Langlands.TraceFormula.AdelicProductTranslate
import Langlands.GroupScheme.GeneralLinearSmoothFunctions

/-! # Archimedean smoothing at joint level as adelic convolution -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open Langlands.GroupScheme
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph K (r+1)
local notation "s" => C.traceInfiniteMap hr h1

private local instance : AlgebraicGeometry.LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

/-- Projection from the covering group to the infinite matrix group. -/
def traceInfiniteProjection : E →* A :=
  (AdelicGL.infinite K (r+1)).toMonoidHom.comp (kpNumberFieldAdelicProjection C.datum)

local notation "p" => C.traceInfiniteProjection

theorem traceInfiniteProjection_scheme (x : E) :
    p x = e∞ (AdelicGroupPoints.infinite K S (π x)) := by
  rw [GeneralLinearGroupPoints.infiniteHomeomorph_infinite]
  exact congrArg (AdelicGL.infinite K (r+1))
    ((GeneralLinearGroupPoints.adelicEquiv K (r+1)).apply_symm_apply
      (kpNumberFieldAdelicProjection C.datum x)).symm

theorem traceInfiniteProjection_section (a : A) : p (s a) = a := by
  change AdelicGL.infinite K (r+1) (kpNumberFieldAdelicProjection C.datum (s a)) = a
  rw [C.projection_traceInfiniteMap, AdelicGL.infinite_ofInfinite]

theorem isCoverTestFunction_cut (L W : Subgroup E) (hl : L ≤ W) :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsFiniteLevelSubgroup π L → IsOpen (W : Set E) → ∀ φ : SmoothCompactKernel K (r+1),
      let k := (W : Set E).indicator (φ.val.val ∘ p)
      Continuous k → HasCompactSupport k → IsCoverTestFunction π k := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro hL hw φ k hk hkc
  have hzero (b : E) (hb : b ∈ L) : p b = 1 := by
    rw [C.traceInfiniteProjection_scheme, hL.1 b hb, map_one]
  refine ⟨⟨hk, ?_, L, hL, ?_⟩, hkc, L, hL, ?_⟩
  · intro x
    by_cases hx : x ∈ W
    · refine ⟨(GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K (r+1)).symm
        (φ.leftTranslate (p x)⁻¹).val, ?_⟩
      filter_upwards [hw.mem_nhds (show (1 : E) ∈ (W : Set E) from W.one_mem)] with y hy a ha
      have hpy : p y = e∞ a := by
        rw [C.traceInfiniteProjection_scheme, ha, AdelicGroupPoints.infinite_ofInfinite]
      change (W : Set E).indicator (φ.val.val ∘ p) (x * y) =
        (φ.leftTranslate (p x)⁻¹).val.val (e∞ a)
      rw [Set.indicator_of_mem (W.mul_mem hx hy), Function.comp_apply, map_mul, hpy,
        SmoothCompactKernel.leftTranslate_apply, inv_inv]
    · refine ⟨0, ?_⟩
      filter_upwards [hw.mem_nhds (show (1 : E) ∈ (W : Set E) from W.one_mem)] with y hy a _
      exact Set.indicator_of_notMem (show x * y ∉ (W : Set E) from
        fun h => hx ((W.mul_mem_cancel_right hy).mp h)) _
  · intro b hb x
    simp only [k, Set.indicator, SetLike.mem_coe, W.mul_mem_cancel_right (hl hb),
      Function.comp_apply, map_mul, hzero b hb, mul_one]
  · intro b hb x
    simp only [k, Set.indicator, SetLike.mem_coe, W.mul_mem_cancel_left (hl hb),
      Function.comp_apply, map_mul, hzero b hb, one_mul]

variable (V : Finset (HeightOneSpectrum (𝓞 K)))
local notation "U" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
local notation "ι" => (fun v : V => C.traceFiniteInclusion v.val)
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

theorem exists_traceLevelIntegral (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : ∀ v, OpenSubgroup (G v)) (φ : SmoothCompactKernel K (r+1)),
      ∃ k : E → ℂ, IsCoverTestFunction π k ∧ ∃ a : ℝ≥0, 0 < a ∧ ∀ z : Lp ℂ 2 ν,
      (∀ b ∈ kpJointLevel ι U (fun v => (B v).toSubgroup), kpL2RightAction ν hν (C.traceFiniteMap b) z = z) →
      (∫ y, φ.val.val y • kpL2RightAction ν hν (s y) z ∂m) =
        kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν k ((a : ℂ) • z) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro ν hν hfin B φ
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  let := cov.t2Space
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let := isHaarMeasure_coverHaarMeasure cov
  let J := C.traceJointLevel V (fun v => (B v).toSubgroup)
  have hJ : {x : E | x ∈ kpFiniteAdelicCover C.datum → x ∈ J} ∈ 𝓝 (1 : E) :=
    C.traceJointLevel_nhds V D hv B
  obtain ⟨L,hL,hK,hsub⟩ := exists_compactFiniteLevel_subset cov hJ
  have hker : L ≤ (p).ker := by
    intro x hx
    change p x = 1
    rw [C.traceInfiniteProjection_scheme, hL.1 x hx, map_one]
  have ho : ∀ᶠ x in 𝓝 (1 : E), p x = 1 → x ∈ L := by
    obtain ⟨N,hN,hn⟩ := hL.2
    filter_upwards [hN] with x hx he
    apply hn x hx
    apply (e∞).injective
    rw [← C.traceInfiniteProjection_scheme, he, map_one]
  have hp : Continuous p := (AdelicGL.infinite K (r+1)).continuous.comp
    (kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj)
  have ht := C.continuous_traceInfiniteMap hr h1
  have hs := C.traceInfiniteProjection_section hr h1
  have hc : ∀ y x, p x = 1 → Commute (s y) x := C.traceInfiniteMap_commute hr h1
  let W := kpSplitLevel p s L hs hc
  let k := (W : Set E).indicator (φ.val.val ∘ p)
  have hf : Continuous φ.val.val := ArchimedeanGL.continuous K (r+1) φ.val
  obtain ⟨hk,hkc⟩ := kpSplitLevel_test hs hc hker hp ht hK ho hf φ.property
  have hw := (isClopen_kpSplitLevel hs hc hp ht hK ho).isOpen
  obtain ⟨a,ha,h⟩ := exists_kpSplitLevel_integral (H := Lp ℂ 2 ν) hs hc hker hp ht hK ho
    (coverHaarMeasure cov) m
  refine ⟨k, C.isCoverTestFunction_cut L W (le_kpSplitLevel hs hc hker) hL hw φ hk hkc, a,ha, ?_⟩
  intro z hz
  let u := fun x => kpL2RightAction ν hν x z
  have hinv : ∀ x b, b ∈ L → u (x * b) = u x := by
    intro x b hb
    have hj : b ∈ J := hsub hb (hker hb)
    obtain ⟨b',hb',rfl⟩ := hj
    simp only [u, map_mul, Module.End.mul_apply, hz b' hb']
  rw [h _ hf u (C.continuous_infinite_orbit hr h1 ν hν hfin z) hinv]
  change (a : ℂ) • (∫ x, k x • u x ∂coverHaarMeasure cov) = _
  unfold kpTraceCoverIntegral
  rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [u, map_smul]
    exact smul_comm _ _ _)

end Langlands.KazhdanPatterson.KPTraceCoverData
