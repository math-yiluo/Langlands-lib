import Langlands.Covering.KazhdanPatterson.KPSelectedCoverVolume
import Langlands.Covering.KazhdanPatterson.KPTensorWordRemainder
import Langlands.Covering.KazhdanPatterson.KPTraceQuotientCentre
import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodWeil

/-! # Haar normalization of the tensor word comparison -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 460000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.UnitaryOccurrence KPArchRadial
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace

open RankTwoMoments kpTraceCentreCoordinates
open scoped NNReal ENNReal

private theorem haar_box {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ρ ξ : Measure G) [ρ.IsHaarMeasure] [ξ.IsHaarMeasure] (B : Set G) :
    ((Measure.haarScalarFactor ρ ξ : ℝ) : ℂ) * ξ.real B = (ρ.real B : ℂ) := by
  conv_rhs => rw [measureReal_def, Measure.isMulLeftInvariant_eq_smul ρ ξ, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.ofReal_mul]
  rfl

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Y" => kpFiniteAdelicCover D
local notation "Z" => (D).cocycle.Extension
local notation "A" => InfiniteAdelicGL K (r+1)
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
local notation "s" => C.traceInfiniteMap hr h1
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
private local instance : T2Space Y := by
  have := finiteAdelicGL_t2Space K (r+1)
  exact (finiteProjection_cover D C.levels C.proj).t2Space
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
private local instance : SecondCountableTopology Y := by
  have := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

private local instance : SecondCountableTopology A := infiniteGL_secondCountableTopology K (r+1)
open scoped Matrix.Norms.Operator in
private local instance : LocallyCompactSpace A := by
  let : LocallyCompactSpace (ArchimedeanMatrix K (r+1)) := inferInstanceAs
    (LocallyCompactSpace (Fin (r+1) → Fin (r+1) → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace (ArchimedeanGL K (r+1)) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K (r+1))).locallyCompactSpace
  exact (archimedeanGLCoordinates K (r+1)).toHomeomorph.isOpenEmbedding.locallyCompactSpace
local notation "mArch" => ArchimedeanGL.leftHaarMeasure K (r+1)
private local instance : MeasurableSpace A := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace A := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "ρ" => coverHaarMeasure cov
local notation "Q" => C.traceProductAssembly hr h1

/-- The preimage of the linear integral box in the full adelic cover. -/
def adelicIntegralBox (W : Set A) : Set Z := (π₀) ⁻¹' kpTraceLinearBox W

theorem adelicIntegralBox_preimage (W : Set A) :
    (Q).hom ⁻¹' C.adelicIntegralBox W = W ×ˢ C.finiteIntegralBox := by
  ext ⟨x,y⟩
  have hy : C.traceInfiniteProjection y.val = 1 := y.property
  change (C.traceInfiniteProjection (s x * y.val) ∈ W ∧ ∀ v : FinitePlace K,
    kpAdelicGLEval (r+1) (.inl v) ((π₀) (s x * y.val)) ∈ _) ↔ (x ∈ W ∧ _)
  rw [map_mul, C.traceInfiniteProjection_section, hy, mul_one]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro v
  rw [map_mul, map_mul, C.projection_traceInfiniteMap, kpAdelicGLEval_ofInfinite_inl,
    one_mul, kpAdelicGLEval_kpNumberFieldAdelicProjection]

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]

theorem traceProductScale_volume {W : Set A} (hw : MeasurableSet (C.adelicIntegralBox W)) :
    (C.traceProductScale hr h1 η mArch : ℂ) * (ρ).real (C.adelicIntegralBox W) =
      ((mArch).real W : ℂ) * η.real C.finiteIntegralBox := by
  have h := (Q).volume mArch η ρ hw
  rw [C.adelicIntegralBox_preimage hr h1, measureReal_def, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul] at h
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal h

open Filter Langlands.QuotientIntegration RankTwoMoments Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal _root_.Topology
local notation "M" => Z ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r) (fun b => Subtype.ext b.property)
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj
  (Nat.succ_ne_zero r) (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Automorphic
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "e₀" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "j" => adelicHomeomorph K (r+1)
local notation "E" => (j).trans (e₀)
local notation "J" => AdelicGroupPoints K GLG
local notation "ξ" => (Measure.haar : Measure J)
private local instance : T2Space H := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
private local instance : (μG₀).IsHaarMeasure := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
variable [CompactSpace (AdeleQuotient K)]
local notation "s₀" => (periodHaarFactor K α (Nat.succ_ne_zero r) : ℂ) * kpLinearNormalization K r

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Compute the volume of the same box by pushing split Haar to the ordinary group. -/
theorem coverSplitScale_volume (hμ : C.ProjectionMeasure (μG₀) «μ») (i : KPLinearIndex K r)
    (W : Set A) (hw : MeasurableSet W) (h0 : (mArch) W ≠ 0) (ht : (mArch) W ≠ ⊤) :
    MeasurableSet (C.adelicIntegralBox W) ∧
    (n : ℂ) * C.coverSplitScale α «μ» * (ρ).real (C.adelicIntegralBox W) * (s₀) = (mArch).real W := by
  let f := (j).symm ∘ (π₀)
  have h (y : Z) : ((j).trans (e₀)) (f y) = ((d y).1,(P) (d y).2) := by
    rw [ContinuousMulEquiv.trans_apply,show f y = (j).symm ((π₀) y) from rfl,
      ContinuousMulEquiv.apply_symm_apply,C.split_projection_apply]
  have hp := isProperMap_kpSplitCentreQuotientProjection D C.levels C.proj
    (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property)
  obtain ⟨hw',hv⟩ := kpTraceLinearBoxVolume i W hw h0 ht
  have hpre : f ⁻¹' ((j) ⁻¹' kpTraceLinearBox W) = (π₀) ⁻¹' kpTraceLinearBox W := by
    ext x
    simp only [Set.mem_preimage, f, Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
  have hc : Continuous f := (j).symm.continuous.comp
    (kpNumberFieldAdelicProjection_continuous D C.levels C.proj)
  have he : f ∘ (d).symm = (E).symm ∘ Prod.map id (P) := by
    funext x
    apply (E).injective
    simp only [Function.comp_apply,h,ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hmap : ((α.prod «μ»).map (d).symm).map f = (α.prod (μG₀)).map (E).symm := by
    rw [Measure.map_map hc.measurable (show Measurable (d).symm from (d).symm.continuous.measurable), he,
      ← Measure.map_map (show Measurable (E).symm from (E).symm.continuous.measurable) (measurable_id.prodMap hp.continuous.measurable),
      ← Measure.map_prod_map _ _ measurable_id hp.continuous.measurable, Measure.map_id, hμ.2.2]
  have hs : (n : ℂ) * C.coverSplitScale α «μ» * (ρ).real (C.adelicIntegralBox W) =
      kpTraceLinearSplitScale K r α 1 * (ξ).real ((j) ⁻¹' kpTraceLinearBox W) := by
    let := (d).symm.isHaarMeasure_map (α.prod «μ»)
    let := (E).symm.isHaarMeasure_map (α.prod (μG₀))
    rw [coverSplitScale, mul_left_comm, mul_inv_cancel₀ (NeZero.ne (n : ℂ)), mul_one,
      kpTraceLinearSplitScale, inv_one, one_mul, haar_box, haar_box, adelicIntegralBox, ← hpre,
      measureReal_def, ← Measure.map_apply hc.measurable hw', hmap]
    rfl
  refine ⟨by rw [adelicIntegralBox, ← hpre]; exact hc.measurable hw', ?_⟩
  have h₀ : kpLinearNormalization K r * (kpLinearFactors_commonScale K r).choose = 1 :=
    by rw [← (kpLinearFactors_commonScale K r).choose_spec.2 i, kpLinearNormalization_mul_scale]
  rw [hs, measureReal_def, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (kpLinearFactors_commonScale K r).choose_spec.1.le, Complex.ofReal_mul]
  calc
    _ = ((periodHaarFactor K α (Nat.succ_ne_zero r) : ℂ) * kpTraceLinearSplitScale K r α 1) *
        (kpLinearNormalization K r * (kpLinearFactors_commonScale K r).choose) * (mArch).real W := by
      rw [measureReal_def]
      ring
    _ = _ := by rw [periodHaarFactor_mul_splitScale, h₀, one_mul, one_mul]

/-- When an ordinary index is available the trace product scale can be
computed entirely with the finite integral box and the two split factors. -/
theorem traceProductScale_eq (hμ : C.ProjectionMeasure (μG₀) «μ») (i : KPLinearIndex K r) :
    (C.traceProductScale hr h1 «η» mArch : ℂ) =
      (n : ℂ) * C.coverSplitScale α «μ» * (s₀) * «η».real C.finiteIntegralBox := by
  obtain ⟨W,hW,hW'⟩ := exists_compact_mem_nhds (1 : A)
  have h0 := ((mArch).measure_pos_of_mem_nhds hW').ne'
  have ht : (mArch) W ≠ ⊤ := hW.measure_lt_top.ne
  obtain ⟨hw,h₁⟩ := C.coverSplitScale_volume α «μ» hμ i W hW.measurableSet h0 ht
  have h₂ := C.traceProductScale_volume hr h1 «η» hw
  have hb : ((mArch).real W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨h0,ht⟩)
  have hv : ((ρ).real (C.adelicIntegralBox W) : ℂ) ≠ 0 := fun h => hb (by rw [← h₁,h,mul_zero,zero_mul])
  apply mul_right_cancel₀ hv
  rw [h₂, ← h₁]
  ring

variable (V : Finset (FinitePlace K))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable (e : ∀ v : FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
private local instance (v : FinitePlace K) : MeasurableSpace
    (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : FinitePlace K) : BorelSpace
    (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩
include heK in
/-- The conversion for matched word kernels is the product of the local
projection factors when the ordinary index type is inhabited. -/
theorem tensorWordScale_eq_prod (hμ : C.ProjectionMeasure (μG₀) «μ») (i : KPLinearIndex K r) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (a : V → ℝ≥0),
    (∀ v, (m v).map (projection ((τ) v)) = a v • kpLinearCompletionHaar e he r v.val) →
    C.tensorWordScale V hv hr h1 hV S α «η» mArch «μ» m = ∏ v, (a v : ℂ) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm a ha
  have h := congrArg Complex.ofReal (C.selectedCoverMass_volume V hv hV S «η» m e he heK a ha)
  rw [Complex.ofReal_mul, Complex.ofReal_prod] at h
  have hq : (n : ℂ) ≠ 0 := NeZero.ne _
  have hc := C.coverSplitScale_ne_zero α «μ»
  have hs : (s₀) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (periodHaarFactor_pos («F» := K) (α := α) (Nat.succ_ne_zero r)).ne'))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpLinearFactors_commonScale K r).choose_spec.1.ne'))
  unfold tensorWordScale
  dsimp only
  rw [← h, inv_div, div_eq_iff (mul_ne_zero hq hs), div_eq_iff hc,
    C.traceProductScale_eq hr h1 «η» α «μ» hμ i]
  ring

end KPTraceCoverData
end Langlands.KazhdanPatterson
