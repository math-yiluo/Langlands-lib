import Langlands.Covering.KazhdanPatterson.KPJointLinearInsertion
import Langlands.Covering.KazhdanPatterson.KPJointSplitOperator
import Langlands.Covering.KazhdanPatterson.KPJointSplitAverage
import Langlands.Covering.KazhdanPatterson.KPTraceLinearSplitIntegral

/-! # Integrated ordinary words for a joint source -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 650000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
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

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin 2)
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option quotPrecheck false
local notation "Letter" => W × Fin 3 × Bool
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "G" v:max => FiniteLocalGL K 2 v
local notation "μ" v:max => sphericalHaar (padicField v) 1

private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology 2
private local instance (v : FinitePlace K) : T2Space (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space 2
private local instance (v : FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace 2
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
open KTheory
attribute [local instance] trivialCoefficientAction
local notation "N" => AdelicGL.determinantNormOne K (1 + 1)
local notation "A" => AdelicGL K 2
local notation "e" => adelicHomeomorph K 2
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero 1))
local notation "X" => fun w : Letter => G w.1.val
local notation "ν" => fun w : Letter => μ w.1.val
local notation "R" => kpTraceLinearAction K 1
local notation "π" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (1 + 1))
  (Measure.haar : Measure (normOneSubgroup K GLG))

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable [T2Space (AdelicGL K 2)] [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))] [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))] [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (δ₀ : Measure (AdelicGL.determinantNormOne K (1 + 1))) [δ₀.IsHaarMeasure]
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    (hk : Continuous (kpJointFullLinearTest a f)) (hK : HasCompactSupport (kpJointFullLinearTest a f))

private local instance : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

/-- Ordinary convolution on the canonical automorphic space from the joint source. -/
def kpJointLinearOperator : H →L[ℂ] H :=
  kpTraceSplitOperator d α 1 δ₀ R kpTraceLinearAction.norm kpTraceLinearAction.continuous hk hK

theorem kpJointLinearOperator.apply (x : H) :
    kpJointLinearOperator α δ₀ hk hK x =
      ∫ m, kpJointLinearTest (kpJointSplitSource α a) f m • R m x ∂δ₀ := by
  exact congrArg (fun b : N → ℂ => ∫ m, b m • R m x ∂δ₀) (kpJointFullLinearTest_normalized α a f)

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}

theorem kpJointFiniteData.linear_integral (h : kpJointFiniteData C f u) (l : List Letter) (x : H) :
    (∫ m, kpJointLinearTest (kpJointSplitSource α a) (kpJointWordLinear l f) m • R m x ∂δ₀) =
      kpTraceAmbientWord (r := 1) l (kpJointLinearOperator α δ₀ hk hK x) := by
  let j := fun (w : Letter) (g : (X) w) => (e) (kpLinearPlaceMap K 1 w.1.val g)
  have hj : ∀ w, Continuous (j w) := fun w => kpTraceLinearCoordinate.continuous w.1.val
  have hop : ∀ (w : Letter) (y : H), kpTraceAmbientLetter (r := 1) w y =
      ∫ g, kpTraceLinearLetter (r := 1) w g • R ((d) (j w g)).2 y ∂μ w.1.val := by
    intro w y
    rw [kpTraceAmbientLetter.apply]
    simp only [j,kpTraceLinearAction.split,ContinuousMulEquiv.symm_apply_apply]
    rfl
  have hsf : ∀ w : Letter, SigmaFinite ((ν) w) := fun w => by
    have := sphericalHaar_isHaar (padicField w.1.val) 1
    have : SecondCountableTopology (G w.1.val) := inferInstance
    have : LocallyCompactSpace (G w.1.val) := inferInstance
    infer_instance
  rw [← kpJointFullLinearTest_normalized, h.linear_word]
  exact kpTraceInsertWord.split_integral («X» := X) d α 1 δ₀ R kpTraceLinearAction.norm
    kpTraceLinearAction.continuous ν hj (fun w => (kpTraceLinearLetter (r := 1) w).continuous)
    (fun w => (kpTraceLinearLetter (r := 1) w).hasCompactSupport) hk hK kpTraceAmbientLetter hop l x

local notation "k" => kpJointFullLinearTest a f

set_option maxHeartbeats 8500000 in
theorem kpJointLinearOperator.canonical [(δ).IsHaarMeasure] :
    kpJointLinearOperator α (δ) hk hK = kpTraceLinearSplitScale K 1 α 1 •
      canonicalIntegratedAction K GLG hGL ((k) ∘ (e)) ((hk.comp (e).continuous).integrable_of_hasCompactSupport
        (hK.comp_homeomorph (e).toHomeomorph)) := by
  ext1 x
  let D := (e).trans d
  have he (m : N) : kpTraceNormalizedSplit d α 1 k m = kpTraceSplitAverage D α ((k) ∘ (e)) m := by
    unfold kpTraceNormalizedSplit kpTraceSplitAverage
    apply integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (1 : ℂ)⁻¹ * k ((d).symm (p, m)) = k ((e) ((e).symm ((d).symm (p, m))))
    rw [ContinuousMulEquiv.apply_symm_apply, inv_one, one_mul]
  change (∫ m, kpTraceNormalizedSplit d α 1 k m • R m x ∂(δ)) = _
  rw [_root_.smul_apply, kpTraceLinearSplitScale,
    inv_one, one_mul]
  simp_rw [he]
  rw [kpTraceSplitAverage_integral D Measure.haar α (δ) ((k) ∘ (e)) (hk.comp (e).continuous)
    (hK.comp_homeomorph (e).toHomeomorph) _ (kpTraceLinearAction.continuous x), NNReal.smul_def,
    Complex.coe_smul]
  have hact : (fun g => ((k) ∘ (e)) g • R (D g).2 x) = (fun g => k ((e) g) • π g x) := by
    funext g
    change k ((e) g) • R ((d) ((e) g)).2 x = k ((e) g) • π g x
    rw [kpTraceLinearAction.split, ContinuousMulEquiv.symm_apply_apply]
  rw [hact]
  rfl

end Langlands.KazhdanPatterson
