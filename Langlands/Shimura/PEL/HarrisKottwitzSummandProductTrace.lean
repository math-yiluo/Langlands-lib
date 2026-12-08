import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Shimura.PEL.HarrisKottwitzSummandRealOperator
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum

/-! # The real and finite product operators in the compact quotient trace -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis.OperatorIdeals
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.HarishChandraSchwartz Langlands.TraceFormula
open LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "Q" => QuotientPoints s

local instance summandProductFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance summandProductFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}

omit [IsScalarTower E F A] in
/-- The product of the integrated real test and finite Hecke operators on an
invariant automorphic Hilbert summand. -/
def harrisSummandProductOperator
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) {χ : Z →* ℂˣ}
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] (f : TestFunction s χ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ g : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V) :
    V →L[ℂ] V :=
  D.harrisSummandRealOperator hVc hVi mr f * D.harrisSummandLevelOperator K χ mf a hVc hVi

omit [IsScalarTower E F A] in
set_option maxHeartbeats 10000000 in
/-- The summand product agrees with the compression of the adelic test
operator, with the scalar comparing the two ambient Haar measures. -/
theorem harrisSummandProductOperator_eq_compression
    [SecondCountableTopology Gf] (hD : D.IsDivision) (K : CompactOpenLevel Gf) {χ : Z →* ℂˣ}
    (mr : Measure G₁) [mr.IsHaarMeasure] (f : TestFunction s χ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    {c : ℝ≥0}
    (hm : (Measure.map (fun x : G₁ × Gf => (x : Q)) (mr.prod mf) : Measure Q) =
      c • D.normOneQuotientPointsHaar hD hG)
    (ψ : Ga → ℂ) (hψI : Integrable ψ (Measure.haar : Measure Ga))
    (havg : ∀ z : normOneSubgroup ℚ G,
      let y := D.normOneAdelicPointsContinuousEquiv hD hG z
      canonicalNormOneAverage ℚ G hG ψ z = f.toFun y.1.val *
        finiteWeightedTest s χ (toSchwartzBruhat K a) y.2)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ g : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V) :
    letI : CompleteSpace V := hVc.completeSpace_coe
    D.harrisSummandProductOperator K mr f mf a hVc hVi =
      (c : ℂ) • summandCompression V (canonicalIntegratedAction ℚ G hG ψ hψI) := by
  let : CompleteSpace V := hVc.completeSpace_coe
  let P := D.harrisSummandRealOperator hVc hVi mr f
  let B := D.harrisSummandLevelOperator K χ mf a hVc hVi
  let b := D.harrisFiniteRightAction hG
  let r := D.harrisNormOneRightAction hG
  let φ := toSchwartzBruhat K a
  let op := canonicalIntegratedAction ℚ G hG ψ hψI
  have hr (v : V) :
      (P v).val = ∫ u : G₁, f.toFun u.val • r u v.val ∂mr := by
    change V.subtypeL (P v) = _
    rw [harrisSummandRealOperator_apply, ← V.subtypeL.integral_comp_comm
      (D.integrable_harrisSummandNormOneOrbit hVi mr f v)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    change V.subtypeL (f.toFun u.val • D.harrisSummandNormOneAction hVi u v) =
      f.toFun u.val • r u v.val
    rw [map_smul]
    rfl
  apply ContinuousLinearMap.ext
  intro x
  have hb : (B x).val = ∫ g : Gf, finiteWeightedTest s χ φ g • b g x.val ∂mf := by
    rw [harrisSummandLevelOperator_coe, harrisFiniteIntegratedAction_apply]
  have hp : (P (B x)).val = (c : ℂ) • op x.val := by
    rw [hr, hb]
    exact (D.canonicalIntegratedAction_eq_harrisProductIntegral hG hD mr mf hm f φ ψ hψI havg x.val).symm
  change P (B x) = (c : ℂ) • V.orthogonalProjectionOnto (op x.val)
  calc
    P (B x) = V.orthogonalProjectionOnto (P (B x)).val :=
      (V.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
    _ = _ := by rw [hp, map_smul]

omit [IsScalarTower E F A] in
/-- The product on the summand is trace class for a compact adelic extension. -/
theorem harrisSummandProductOperator_isTraceClass
    [SecondCountableTopology Gf] (hD : D.IsDivision) (K : CompactOpenLevel Gf) {χ : Z →* ℂˣ}
    (mr : Measure G₁) [mr.IsHaarMeasure] (f : TestFunction s χ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    {c : ℝ≥0}
    (hm : (Measure.map (fun x : G₁ × Gf => (x : Q)) (mr.prod mf) : Measure Q) =
      c • D.normOneQuotientPointsHaar hD hG)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ g : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V) :
    letI : CompleteSpace V := hVc.completeSpace_coe
    IsTraceClass (D.harrisSummandProductOperator K mr f mf a hVc hVi) := by
  let : CompleteSpace V := hVc.completeSpace_coe
  let φ := toSchwartzBruhat K a
  obtain ⟨ψ, hψ, havg⟩ := D.exists_adelicTestFunction_canonicalNormOneAverage hD hG f φ
  have hψI : Integrable ψ (Measure.haar : Measure Ga) :=
    hψ.1.1.integrable_of_hasCompactSupport hψ.2.1
  have htr := (D.canonicalIntegratedAction_eq_geometricSide hD hG f φ ψ hψ hψI havg).1
  rw [D.harrisSummandProductOperator_eq_compression hD K mr f mf a hm ψ hψI havg hVc hVi]
  exact isTraceClass_smul _ _ (isTraceClass_compression V _ htr)

omit [IsScalarTower E F A] in
set_option maxHeartbeats 10000000 in
/-- The sum of the product traces over an orthogonal Hilbert decomposition
equals the trace of the adelic test with product Haar normalization. -/
theorem harrisSummandProductOperator_trace_hasSum
    [SecondCountableTopology Gf] (hD : D.IsDivision) (K : CompactOpenLevel Gf) {χ : Z →* ℂˣ}
    (mr : Measure G₁) [mr.IsHaarMeasure] (f : TestFunction s χ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    {c : ℝ≥0}
    (hm : (Measure.map (fun x : G₁ × Gf => (x : Q)) (mr.prod mf) : Measure Q) =
      c • D.normOneQuotientPointsHaar hD hG)
    (ψ : Ga → ℂ) (hψI : Integrable ψ (Measure.haar : Measure Ga))
    (havg : ∀ z : normOneSubgroup ℚ G,
      let y := D.normOneAdelicPointsContinuousEquiv hD hG z
      canonicalNormOneAverage ℚ G hG ψ z = f.toFun y.1.val *
        finiteWeightedTest s χ (toSchwartzBruhat K a) y.2)
    (hψ : IsAdelicTestFunction ℚ G ψ) {I : Type} (V : I → Submodule ℂ L₂)
    (hVc : ∀ i, IsClosed (V i : Set L₂))
    (hVi : ∀ i (g : Ga), ∀ x ∈ V i, canonicalL2BoundedRightAction hG g x ∈ V i)
    (hV : IsHilbertSum ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ)) :
    letI (i : I) : CompleteSpace (V i) := (hVc i).completeSpace_coe
    HasSum (fun i => operatorTrace (D.harrisSummandProductOperator K mr f mf a (hVc i) (hVi i)))
      ((c : ℂ) * operatorTrace (canonicalIntegratedAction ℚ G hG ψ hψI)) := by
  let (i : I) : CompleteSpace (V i) := (hVc i).completeSpace_coe
  let op := canonicalIntegratedAction ℚ G hG ψ hψI
  let φ := toSchwartzBruhat K a
  have htr := (D.canonicalIntegratedAction_eq_geometricSide hD hG f φ ψ hψ hψI havg).1
  have h := (hilbertSum_trace_hasSum V hV op htr).2.mul_left (c : ℂ)
  have he (i : I) : operatorTrace (D.harrisSummandProductOperator K mr f mf a (hVc i) (hVi i)) =
      (c : ℂ) * operatorTrace ((V i).orthogonalProjectionOnto ∘L op ∘L (V i).subtypeL) := by
    rw [D.harrisSummandProductOperator_eq_compression hD K mr f mf a hm ψ hψI havg (hVc i) (hVi i)]
    exact operatorTrace_smul _ _ (isTraceClass_compression (V i) op htr)
  exact (funext he).symm ▸ h

end Langlands.Shimura.CentralSimpleUnitaryData
