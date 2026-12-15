import Langlands.Covering.KazhdanPatterson.KPTraceLinearCuspidal

/-! # The canonical cuspidal operator for a normalized determinant split -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
  {r : ℕ}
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
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open GeneralLinearGroupPoints PositiveRealTorus
local notation "A" => AdelicGroupPoints K GLG
local notation "π" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "R" => kpTraceLinearAction K r
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))

variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)

variable (K r) in
/-- Haar conversion from split coordinates combined with the tensor normalization. -/
def kpTraceLinearSplitScale [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure] : ℂ :=
  letI := ((e).trans d).symm.isHaarMeasure_map (α.prod (δ))
  c⁻¹ * ((Measure.haarScalarFactor ((α.prod (δ)).map ((e).trans d).symm)
    (Measure.haar : Measure A) : ℝ) : ℂ)

theorem kpTraceLinearSlices.splitOperator [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure] {v : Global.FinitePlace K}
    {k : AdelicGL K (r+1) → ℂ} (hs : kpTraceLinearSlices v (k ∘ (e)))
    (ht : IsAdelicTestFunction K GLG (k ∘ (e))) :
    kpTraceLinearOperator (kpTraceNormalizedSplit d α c k)
      (kpTraceLinearSplitScale K r α c • canonicalIntegratedAction K GLG hGL (k ∘ (e))
        (ht.1.1.integrable_of_hasCompactSupport ht.2.1)) := by
  let f := k ∘ (e)
  have hi : Integrable f Measure.haar := ht.1.1.integrable_of_hasCompactSupport ht.2.1
  obtain ⟨hT,hc⟩ := hs.traceClass ht hi
  refine ⟨?_, isTraceClass_smul _ _ hT, fun x => ?_⟩
  · intro x
    have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
    let D := (e).trans d
    have he (m : N) : kpTraceNormalizedSplit d α c k m = c⁻¹ * kpTraceSplitAverage D α f m := by
      unfold kpTraceNormalizedSplit kpTraceSplitAverage
      rw [← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun p => ?_)
      change c⁻¹ * k ((d).symm (p, m)) = c⁻¹ * k ((e) ((e).symm ((d).symm (p, m))))
      rw [ContinuousMulEquiv.apply_symm_apply]
    simp_rw [he, mul_smul]
    rw [integral_smul, _root_.smul_apply, kpTraceLinearSplitScale, mul_smul]
    apply congrArg (c⁻¹ • ·)
    refine Eq.trans ?_ (kpTraceSplitAverage_integral D Measure.haar α (δ) f ht.1.1 ht.2.1 _
      (kpTraceLinearAction.continuous x)).symm
    rw [NNReal.smul_def, Complex.coe_smul]
    apply congrArg (_ • ·)
    change (∫ g, f g • π g x ∂Measure.haar) = _
    apply integral_congr_ae (Eventually.of_forall fun g => ?_)
    change f g • π g x = f g • R ((d) ((e) g)).2 x
    rw [kpTraceLinearAction.split, ContinuousMulEquiv.symm_apply_apply]
  · rw [_root_.smul_apply]
    exact Submodule.smul_mem _ _ (hc x)

end Langlands.KazhdanPatterson
