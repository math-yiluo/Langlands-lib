import Langlands.Covering.KazhdanPatterson.KPSelectedCoverIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceLinearBox
import Langlands.Covering.KazhdanPatterson.KPLeviTwistedScalars

/-! # Volume of the integral box in selected finite cover coordinates -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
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
open scoped NNReal
open kpTraceCentreCoordinates

section Product
variable {U G Y : Type} [Group U] [Group G] [Group Y]
    [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace Y]
    [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

/-- The pushforward scalar computed on any measurable set in the target. -/
theorem KPArchRadial.ProductAssembly.volume (q : ProductAssembly U G Y)
    (μ : Measure U) (m : Measure G) (η : Measure Y) [μ.IsHaarMeasure] [m.IsHaarMeasure] [η.IsHaarMeasure]
    {B : Set Y} (hb : MeasurableSet B) :
    q.scale μ m η * η.real B = (μ.prod m).real (q.hom ⁻¹' B) := by
  let := q.haar μ m
  rw [measureReal_def, measureReal_def, ← Measure.map_apply q.proper.continuous.measurable hb,
    Measure.isMulLeftInvariant_eq_smul ((μ.prod m).map q.hom) η, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  rfl

/-- An open image suffices for sets contained in the image. -/
theorem kpJointOpenProduct.volume (q : kpJointOpenProduct U G Y)
    (μ : Measure U) (m : Measure G) (η : Measure Y) [μ.IsHaarMeasure] [m.IsHaarMeasure] [η.IsHaarMeasure]
    {B : Set Y} (hb : MeasurableSet B) (hs : B ⊆ q.hom.range) :
    q.scale μ m η * η.real B = (μ.prod m).real (q.hom ⁻¹' B) := by
  let : LocallyCompactSpace q.hom.range := q.isOpen.locallyCompactSpace
  let : SecondCountableTopology q.hom.range := q.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : (η.comap q.hom.range.subtype).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    η (f := q.hom.range.subtype) q.isOpen.isOpenEmbedding_subtypeVal
  have he : (η.comap q.hom.range.subtype).real (q.hom.range.subtype ⁻¹' B) = η.real B := by
    have h : B ⊆ Set.range (Subtype.val : ↥(q.hom.range : Set Y) → Y) := by
      rw [Subtype.range_coe]
      exact hs
    exact congrArg ENNReal.toReal ((comap_subtype_coe_apply q.isOpen.measurableSet η
      (Subtype.val ⁻¹' B)).trans (congrArg η (Set.image_preimage_eq_of_subset h)))
  rw [← he]
  exact q.assembly.volume μ m (η.comap q.hom.range.subtype) (measurable_subtype_coe hb)
end Product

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
variable (V : Finset (FinitePlace K))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "U" => kpJointTail (D).liftedLevel V
private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : SecondCountableTopology U := by
  have := finitePlace_countable K
  have hsc := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.2.1
  have : ∀ w : W, SecondCountableTopology ((D).liftedLevel (.inl w.val)) := fun w => by
    let := hsc (.inl w.val)
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance
private local instance : T2Space Y := by
  have := finiteAdelicGL_t2Space K (r+1)
  exact (finiteProjection_cover D C.levels C.proj).t2Space
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
private local instance : SecondCountableTopology Y := by
  have := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

local notation "I" => fun v : FinitePlace K => GeneralLinearGroup.integralSubgroup (Fin (r+1))
  (kpNumberFieldIntegralRings (K := K) (.inl v))
local notation "T" => fun v : V => (projection ((τ) v)) ⁻¹' (SetLike.coe ((I) v.val))

/-- The inverse image of the integral subgroup at every finite place. -/
def finiteIntegralBox : Set Y := {b | ∀ v : FinitePlace K, b.val.right (.inl v) ∈ (I) v}

theorem finiteIntegralBox_measurable [MeasurableSpace (kpFiniteAdelicCover C.datum)]
    [BorelSpace (kpFiniteAdelicCover C.datum)] : MeasurableSet C.finiteIntegralBox := by
  have := finitePlace_countable K
  have hc := ((D).adelicProjection_isLocalHomeomorph C.levels C.proj).continuous
  unfold finiteIntegralBox
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro v
  exact ((GeneralLinearGroup.isOpen_integralSubgroup _ _ (isOpen_kpNumberFieldIntegralRings
    (K := K) (.inl v))).preimage ((RestrictedProduct.continuous_eval (.inl v)).comp
      (hc.comp (continuous_subtype_val (p := fun b => b ∈ Y))))).measurableSet

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

include hv hV in
private theorem finiteIntegralBox_subset : C.finiteIntegralBox ⊆ (C.selectedCoverMap V).range := by
  intro b hb
  apply (C.selectedCoverMap_range V hV b).mpr
  intro w
  rw [adelicTameLinearLevel, ite_eq_left (hv w)]
  exact hb w.val

include hv hV in
private theorem finiteIntegralBox_preimage : (C.selectedCoverMap V) ⁻¹' C.finiteIntegralBox =
    Set.univ ×ˢ Set.univ.pi (T) := by
  ext z
  have hi (v : V) : (C.selectedCoverMap V z).val.right (.inl v.val) = projection ((τ) v) (z.2 v) := by
    rw [C.selectedCoverMap_val, RestrictedProductCocycleData.coverMap_right_apply,
      kpJointCoordinates.inside _ _ _ _ v, C.traceLocalEquiv_right]
    rfl
  constructor
  · intro h
    exact ⟨trivial, fun v _ => by
      change projection ((τ) v) (z.2 v) ∈ (I) v.val
      rw [← hi]
      exact h v.val⟩
  · intro h v
    by_cases hh : v ∈ V
    · rw [hi ⟨v,hh⟩]
      exact h.2 ⟨v,hh⟩ trivial
    · have h' := (C.selectedCoverMap_range V hV _).mp ⟨z,rfl⟩ ⟨v,hh⟩
      rw [adelicTameLinearLevel, ite_eq_left (hv ⟨v,hh⟩)] at h'
      exact h'

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
section Measure
variable
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((τ) v) (S v)
local notation "lc" => fun v : V => (S v).locallyCompactSpace
local notation "Q" => C.selectedCoverProduct V S hV hv
variable (e : ∀ v : FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
private local instance (v : FinitePlace K) : MeasurableSpace
    (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : FinitePlace K) : BorelSpace
    (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩

include heK in
/-- When the selected Haar measures project with factors `a`, multiplying
the ambient finite volume by the product conversion gives the product of `a`. -/
theorem selectedCoverMass_volume (a : V → ℝ≥0)
    (hm : ∀ v, (m v).map (projection ((τ) v)) = a v • kpLinearCompletionHaar e he r v.val) :
    C.selectedCoverMass V hv hV S η m * η.real C.finiteIntegralBox = ∏ v, (a v : ℝ) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, LocallyCompactSpace ((G) v) := lc
  have := C.compact_selectedCoverTail V hv
  have heq : e = kpTraceCompletion := funext fun v => kpTraceCompletion.unique v (e v) (he v).1 (heK v)
  subst e
  have ht (v : V) : m v ((T) v) = (a v : ENNReal) := by
    have ho : MeasurableSet (SetLike.coe ((I) v.val) : Set (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion)) :=
      (show IsOpen (SetLike.coe ((I) v.val) : Set (GeneralLinear (r+1)
        (HeightOneSpectrum.adicAbv K v.val).Completion)) from GeneralLinearGroup.isOpen_integralSubgroup
          _ _ (isOpen_kpNumberFieldIntegralRings (K := K) (.inl v.val))).measurableSet
    erw [← Measure.map_apply (S v).continuous_projection.measurable ho, hm,
      Measure.smul_apply, kpTraceCompletion.integral_volume, ENNReal.smul_def, smul_eq_mul, mul_one]
  refine ((Q).volume (kpJointTailLaw U) (Measure.pi m) η C.finiteIntegralBox_measurable
    (C.finiteIntegralBox_subset V hv hV)).trans ?_
  change ((kpJointTailLaw U).prod (Measure.pi m)).real ((C.selectedCoverMap V) ⁻¹' C.finiteIntegralBox) = _
  rw [measureReal_def, C.finiteIntegralBox_preimage V hv hV, Measure.prod_prod, measure_univ,
    one_mul, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [ht, ENNReal.coe_toReal]

end Measure
end KPTraceCoverData
end Langlands.KazhdanPatterson
