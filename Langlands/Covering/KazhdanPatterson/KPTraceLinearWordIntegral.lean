import Langlands.Covering.KazhdanPatterson.KPTraceLinearAction
import Langlands.Covering.KazhdanPatterson.KPTraceWordIntegral

/-! # Ordered linear Hecke insertions under the split and central integrals -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (FinitePlace K)}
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

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "G" v:max => FiniteLocalGL K (r + 1) v
local notation "μ" v:max => sphericalHaar (padicField v) r

private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)
private local instance (v : FinitePlace K) : T2Space (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r + 1)
private local instance (v : FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace (r + 1)
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r

open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "X" => fun w : Letter => G w.1.val
local notation "i" => fun w : Letter => (Sum.inl w.1.val : KTheory.NumberFieldPlace K)
local notation "ν" => fun w : Letter => μ w.1.val
local notation "p" => fun w : Letter => kpTraceLinearCoordinate (r := r) w.1.val
local notation "b" => fun w : Letter => ⇑(kpTraceLinearLetter w)

/-- Insert the standard spherical letters into the indicated finite factors in list order. -/
def kpTraceLinearInsert (l : List Letter) (u : ∀ w, (L) w → ℂ) : ∀ w, (L) w → ℂ :=
  kpTraceInsertWordAt («X» := X) («G» := L) ν i p b l u

variable (n : ℕ) [NeZero n]
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "R" => kpTraceLinearAction K r
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

theorem kpTraceLinearInsert.integral [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [SigmaFinite α] (c : ℂ)
    (ρ : Measure (Subgroup.center N)) [SigmaFinite ρ] [IsFiniteMeasureOnCompacts ρ]
    (δ : Measure N) [δ.IsHaarMeasure] [SigmaFinite δ]
    {ψ : Subgroup.center N →* ℂˣ} {a : Subgroup.center N → ℂ} {Λ : Subgroup (Subgroup.center N)}
    (hψ : Continuous ψ) (ha : kpTraceCutoff Λ a)
    {u : ∀ w, (L) w → ℂ} (hu : ∀ᶠ w in cofinite, ∀ k ∈ (J) w, u w k = 1)
    (hk : Continuous (linearTensor Q u)) (hK : HasCompactSupport (linearTensor Q u))
    (l : List Letter) (x : H) :
    (∫ m, kpTraceSplitCut d α c ρ ψ a (linearTensor Q (kpTraceLinearInsert l u)) m • R m x ∂δ) =
      kpTraceAmbientWord l (∫ m, kpTraceSplitCut d α c ρ ψ a (linearTensor Q u) m • R m x ∂δ) := by
  have : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
  let j := fun (w : Letter) (g : (X) w) => (e) (kpLinearPlaceMap K r w.1.val g)
  have hj : ∀ w, Continuous (j w) := fun w => kpTraceLinearCoordinate.continuous w.1.val
  have hop : ∀ (w : Letter) (y : H), kpTraceAmbientLetter w y =
      ∫ g, kpTraceLinearLetter w g • R ((d) (j w g)).2 y ∂μ w.1.val := by
    intro w y
    rw [kpTraceAmbientLetter.apply]
    simp only [j,kpTraceLinearAction.split,ContinuousMulEquiv.symm_apply_apply]
    rfl
  rw [kpTraceLinearInsert,kpTraceInsertWordAt.linear ν i p b Q hu,
    show (fun w g => Q (RestrictedProduct.mulSingle J ((i) w) ((p) w g))) = j from
      funext fun w => funext fun g => kpTraceLinearCoordinate.single n w.1.val g]
  exact kpTraceInsertWord.integral («X» := X) d α c ρ ν δ R kpTraceLinearAction.norm x
    (kpTraceLinearAction.continuous x) hψ ha hj (fun w => (kpTraceLinearLetter w).continuous)
    (fun w => (kpTraceLinearLetter w).hasCompactSupport) hk hK kpTraceAmbientLetter hop l

end Langlands.KazhdanPatterson
