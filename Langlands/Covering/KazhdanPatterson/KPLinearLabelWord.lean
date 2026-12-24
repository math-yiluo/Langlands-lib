import Langlands.Covering.KazhdanPatterson.KPTraceLinearOperator
import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedWord

/-! # Labelled cuspidal traces in the ambient automorphic Hilbert space -/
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

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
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
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
private local instance (S : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
open HarmonicAnalysis
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open ArchimedeanGL
local notation "Q" => fun S : KPLinearIndex K r => cuspidalRealizationClosure K r S.val
variable (d : KPLinearIndex K r → ℝ) (t : ℝ)

/-- Cuspidal input carrying the prescribed label in the canonical quotient. -/
def kpLinearLabelSpace : Submodule ℂ H :=
  (⨆ S : {S // d S = t}, (Q) S.val).topologicalClosure

instance kpLinearLabelSpace.completeSpace : CompleteSpace (kpLinearLabelSpace d t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem closure_le_cusp (S : KPLinearIndex K r) : (Q) S ≤ Cusp :=
  cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule K r S.val
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)

theorem kpLinearLabelSpace.le_cusp : kpLinearLabelSpace d t ≤ Cusp :=
  Submodule.topologicalClosure_minimal _ (iSup_le fun S => closure_le_cusp S.val)
    (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter parabolicDynamic hGL)

theorem kpLinearLabelSpace.project (S : KPLinearIndex K r) (x : (Q) S) :
    (kpLinearLabelSpace d t).starProjection x.val = if d S = t then x.val else 0 := by
  split_ifs with hs
  · exact Submodule.starProjection_eq_self_iff.mpr
      (((le_iSup (fun i : {S // d S = t} => (Q) i.val) ⟨S,hs⟩).trans
        (Submodule.le_topologicalClosure _)) x.property)
  · have ho : kpLinearLabelSpace d t ≤ ((Q) S)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun i => ?_) ((Q) S).isClosed_orthogonal
      intro y hy z hz
      have hn : S ≠ i.val := fun he => hs (he.symm ▸ i.property)
      exact (kpLinearClosure_hilbertSum K r).OrthogonalFamily hn
        ⟨⟨z,closure_le_cusp S hz⟩,hz⟩ ⟨⟨y,closure_le_cusp i.val hy⟩,hy⟩
    have h0 : (kpLinearLabelSpace d t).orthogonalProjectionOnto x.val = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (Submodule.orthogonal_le ho (((Q) S).le_orthogonal_orthogonal x.property))
    exact congrArg (kpLinearLabelSpace d t).subtype h0

local notation "M" => (kpLinearLabelSpace d t).starProjection

/-- A test preserving the cuspidal space needs trace class only on that space. -/
theorem kpLinearLabelSpace.traceClass (B : H →L[ℂ] H)
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL))
    (hc : ∀ x ∈ Cusp, B x ∈ Cusp) : IsTraceClass (B ∘L M) := by
  let R := (Cusp).orthogonalProjectionOnto ∘L M
  have he : B ∘L M = ((Cusp).subtypeL ∘L ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL)) ∘L R := by
    ext1 x
    change B (M x) = (Cusp).starProjection (B ((Cusp).starProjection (M x)))
    have hx := le_cusp d t ((kpLinearLabelSpace d t).starProjection_apply_mem x)
    rw [Submodule.starProjection_eq_self_iff.mpr hx, Submodule.starProjection_eq_self_iff.mpr (hc _ hx)]
  rw [he]
  exact isTraceClass_sandwich _ _ _ hB

/-- Compressing after cutting the input to the label implements exactly the
selection in the sum of ordinary word traces. -/
theorem kpTraceLinearWordTrace.eq_of_label (l : List Letter) (B : H →L[ℂ] H)
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL))
    (hc : ∀ x ∈ Cusp, B x ∈ Cusp) :
    kpTraceLinearWordTrace B d t l = operatorTrace (kpTraceAmbientWord l ∘L (B ∘L M)) := by
  have him (x : H) : (B ∘L M) x ∈ Cusp := hc _
    (kpLinearLabelSpace.le_cusp d t ((kpLinearLabelSpace d t).starProjection_apply_mem x))
  rw [← kpTraceLinearWordTrace.eq_of_cuspidal l _ (kpLinearLabelSpace.traceClass d t B hB hc) him t,
    kpTraceLinearWordTrace.eq_tsum, kpTraceLinearWordTrace.eq_tsum]
  refine tsum_congr fun S => ?_
  simp only [ite_true]
  split_ifs with hs
  · apply congrArg operatorTrace
    ext1 x
    simp only [kpLinearCompression, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      kpLinearLabelSpace.project, hs, ite_true]
  · have h0 : kpLinearCompression K r (kpTraceAmbientWord l ∘L (B ∘L M)) S = 0 := by
      ext1 x
      simp only [kpLinearCompression, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        kpLinearLabelSpace.project, hs, ite_false, map_zero, zero_apply]
    rw [h0, operatorTrace_zero]

variable (V : Finset (FinitePlace K)) (g : SmoothCompactKernel K (r+1))
  (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))

omit [CompactSpace (AdeleQuotient K)] in
theorem kpLinearRestrictedAction.cuspidal (x : H) (hx : x ∈ Cusp) :
    kpLinearRestrictedAction V g f x ∈ Cusp := by
  rw [kpLinearRestrictedAction, L2Factorization.canonicalIntegratedAction_apply]
  have h (a : AdelicGroupPoints K GLG) :
      kpLinearRestrictedTest V g f a • L2Factorization.Rb K GLG hGL a x ∈ Cusp :=
    (Cusp).smul_mem _ ((canonicalFullAEL2CuspidalSubrepresentation K GLG
      centralSplitTorusCharacter parabolicDynamic hGL).apply_mem_toSubmodule a hx)
  by_cases hi : Integrable (fun a => kpLinearRestrictedTest V g f a •
      L2Factorization.Rb K GLG hGL a x) Measure.haar
  · exact integral_mem_of_forall_mem _ hi h
  · rw [integral_undef hi]
    exact (Cusp).zero_mem

/-- The ordered word on the canonical space, with the label projection on the input. -/
def kpLinearLabelWord (l : List ({v // v ∉ V} × Fin (r + 2) × Bool)) : H →L[ℂ] H :=
  kpTraceAmbientWord l ∘L (kpLinearRestrictedAction V g f ∘L M)

theorem kpLinearLabelWord.traceClass (l : List ({v // v ∉ V} × Fin (r + 2) × Bool)) :
    IsTraceClass (kpLinearLabelWord d t V g f l) :=
  isTraceClass_postcomp _ _ (kpLinearLabelSpace.traceClass d t _
    (kpLinearRestrictedAction_traceClass V g f) (kpLinearRestrictedAction.cuspidal V g f))

theorem kpLinearRestrictedWordTrace.eq_label (l : List ({v // v ∉ V} × Fin (r + 2) × Bool)) :
    kpLinearRestrictedWordTrace V g f d t l =
      kpLinearNormalization K r * operatorTrace (kpLinearLabelWord d t V g f l) :=
  congrArg (kpLinearNormalization K r * ·) (kpTraceLinearWordTrace.eq_of_label d t l _
    (kpLinearRestrictedAction_traceClass V g f) (kpLinearRestrictedAction.cuspidal V g f))

end Langlands.KazhdanPatterson
