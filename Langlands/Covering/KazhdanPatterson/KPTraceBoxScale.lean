import Langlands.Covering.KazhdanPatterson.KPTraceProductWeights
import Langlands.Covering.KazhdanPatterson.KPTraceLinearBox
import Langlands.Covering.KazhdanPatterson.KPTraceSplitBox
import Langlands.Covering.KazhdanPatterson.KPTraceQuotientCentre

/-! # The covering split scalar in terms of the ordinary compression scale -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic OperatorDeterminantSlice
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "σ" => C.rationalLift
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open ArchimedeanGL HarmonicAnalysis
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "E" => (D).cocycle.Extension
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "j" => adelicHomeomorph K (r+1)
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "A" => AdelicGroupPoints K GLG
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "mArch" => ArchimedeanGL.leftHaarMeasure K (r+1)
private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
open scoped ENNReal

/-- With matched quotient measures and equal cutoff masses, multiplying the
covering action scalar by a box volume recovers the ordinary compression
scalar times the volume of the archimedean part alone. -/
def BoxScaleStatement [CompactSpace (AdeleQuotient K)] : Prop :=
  ∀ [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [(μG₀).IsHaarMeasure]
    [MeasurableSpace M] [MeasurableSpace E]
    (_S : KPLinearIndex K r) (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (b : ℂ)
    (t : KPTraceCentralTest Δ) (dg : Measure M) (η₀ : Measure E),
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace M] [BorelSpace E] [dg.IsHaarMeasure] [η₀.IsHaarMeasure],
    dg.map (P) = (μG₀) → ∀ s : KPTraceCentralTest Γ, (∫ z, t.w z ∂t.μ) = (∫ z, s.w z ∂s.μ) →
    ∀ W : Set G, MeasurableSet W → (mArch) W ≠ 0 → (mArch) W ≠ ⊤ →
    MeasurableSet ((π₀) ⁻¹' kpTraceLinearBox W) ∧
    kpSplitActionScale d α dg s η₀ b * η₀.real ((π₀) ⁻¹' kpTraceLinearBox W) =
      kpTraceLinearCompressionScale α b t * (mArch).real W

theorem boxScale [CompactSpace (AdeleQuotient K)] : C.BoxScaleStatement := by
  intro _ _ _ _ _ _ _ _ S α _ b t dg η₀
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ hmap s hcut W hw h0 ht
  obtain ⟨_,_,_,_,_,_,h₂,hsc,hl,hlc,_,he,he',_,hm,hm'⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let f := (j).symm ∘ (π₀)
  have h (y : E) : ((j).trans e) (f y) = ((d y).1,(P) (d y).2) := by
    rw [ContinuousMulEquiv.trans_apply,show f y = (j).symm ((π₀) y) from rfl,
      ContinuousMulEquiv.apply_symm_apply,C.split_projection_apply]
  have hp := isProperMap_kpSplitCentreQuotientProjection D C.levels C.proj
    (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property)
  obtain ⟨hw',hv⟩ := kpTraceLinearBoxVolume S W hw h0 ht
  have hpre : f ⁻¹' ((j) ⁻¹' kpTraceLinearBox W) = (π₀) ⁻¹' kpTraceLinearBox W := by
    ext x
    simp only [Set.mem_preimage, f, Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
  have ha := kpTraceSplitBox ((j).trans e) d f (P) h hp.continuous α (μG₀) dg hmap t s hcut
    (Measure.haar : Measure A) η₀ b _ hw'
  rw [hpre] at ha
  refine ⟨ha.1,ha.2.trans ?_⟩
  rw [kpTraceLinearCompressionScale,kpLinearNormalization,inv_inv,measureReal_def,hv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (kpLinearFactors_commonScale K r).choose_spec.1.le,
    Complex.ofReal_mul,mul_assoc]
  rfl

end KPTraceCoverData
end Langlands.KazhdanPatterson
