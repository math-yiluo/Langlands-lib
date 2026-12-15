import Langlands.Covering.KazhdanPatterson.KPTraceLinearMeasure
import Langlands.TraceFormula.CanonicalCuspidalSummandExpansion

/-! # Canonical and matrix forms of the linear trace -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj NNReal Classical
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
open QuotientIntegration JacquetLanglands
local notation "G" => normOneSubgroup K GLG
local notation "Γ" => rationalNormOneSubgroup K GLG
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "p" => normOneAdelicHomeomorph K (r+1)
local notation "μ" => normOneRationalQuotientHaarMeasure K GLG
local notation "Q" => canonicalNormOneQuotientHomeomorph K GLG hGL

local notation "E" => kpTraceLinearQuotientHomeomorph K r
local notation "ν" => Measure.map E μ
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
local notation "C" => canonicalRationalSubgroup K GLG
local notation "j" => Homeomorph.trans (Homeomorph.symm E) Q
local notation "Y" => Lp ℂ 2 ν
local notation "R" => kpTraceLinearAction K r
open Analysis Analysis.OperatorIdeals

variable (K r) in
/-- Pullback of canonical classes to the rational matrix quotient. -/
def kpTraceLinearUnitary : H ≃ₗᵢ[ℂ] Y := by
  let := canonicalQuotient_borelSpace K GLG centralSplitTorusCharacter hGL
  let t := (j).toMeasurableEquiv
  have ht : MeasurePreserving t ν (canonicalMeasure K GLG) := kpTraceLinearQuotientHomeomorph.preserving
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ t ht) ?_
  intro y
  refine ⟨Lp.compMeasurePreserving t.symm ht.symm y, ?_⟩
  change Lp.compMeasurePreserving t ht (Lp.compMeasurePreserving t.symm ht.symm y) = y
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp only [t.symm_comp_self]
  exact Lp.compMeasurePreserving_id_apply y

local notation "U" => kpTraceLinearUnitary K r

theorem kpTraceLinearUnitary.intertwine
    (hν : ∀ g : N, MeasurePreserving (rightTranslate Δ g) ν ν) (g : N) (x : H) :
    U (R g x) = quotientRightRegular Δ ν hν g (U x) := by
  have ht : MeasurePreserving j ν (canonicalMeasure K GLG) := kpTraceLinearQuotientHomeomorph.preserving
  have hs := canonicalMeasure_rightInvariant K GLG centralSplitTorusCharacter hGL ((e).symm g.val)
  change Lp.compMeasurePreserving j ht
      (Lp.compMeasurePreserving (LeftCosetSpace.rightTranslate C ((e).symm g.val)) hs x) =
    Lp.compMeasurePreserving (rightTranslate Δ g) (hν g) (Lp.compMeasurePreserving j ht x)
  simp only [← Lp.compMeasurePreserving_comp_apply,kpTraceLinearQuotientHomeomorph.translate]

variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
local notation "δ" => Measure.map p (Measure.haar : Measure G)

theorem kpTraceLinearUnitary.haar : (δ).IsHaarMeasure ∧ (δ).IsMulRightInvariant := by
  have := AdelicGroupPoints.normOneHaarRightInvariant K GLG (hGL).smooth (hGL).connectedSpace
  exact ⟨(p).isHaarMeasure_map Measure.haar, isMulRightInvariant_map p Measure.haar⟩

set_option maxHeartbeats 5000000 in
theorem kpTraceLinearUnitary.trace [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [DiscreteTopology Δ] [(δ).IsHaarMeasure] [(δ).IsMulRightInvariant]
    {k : N → ℂ} {T : H →L[ℂ] H} (hT : ∀ x, T x = ∫ g, k g • R g x ∂δ)
    (ht : IsTraceClass T) : kpTraceOperatorTrace Δ δ k (operatorTrace T) := by
  let B := ((U).toLinearIsometry.toContinuousLinearMap.comp T).comp
    (U).symm.toLinearIsometry.toContinuousLinearMap
  have hb (x : H) : U (T x) = B (U x) := by
    change U (T x) = U (T ((U).symm (U x)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨hclass,htr⟩ := isTraceClass_and_operatorTrace_eq_of_intertwines U T B hb ht
  have hν : IsCompatible Δ δ Measure.count ν := kpTraceLinearQuotientHomeomorph.compatible
  refine ⟨ν,hν,B,?_,hclass,htr.symm⟩
  intro y
  obtain ⟨x,rfl⟩ := (U).surjective y
  rw [← hb,hT]
  refine ((U).toLinearIsometry.integral_comp_comm _).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with g
  change U (k g • R g x) = _
  rw [map_smul,kpTraceLinearUnitary.intertwine hν.right_invariant]

end Langlands.KazhdanPatterson
