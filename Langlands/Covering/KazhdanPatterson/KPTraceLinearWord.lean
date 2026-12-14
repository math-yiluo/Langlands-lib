import Langlands.Covering.KazhdanPatterson.KPTraceWordComparison

/-! # Ordered words on linear cuspidal summands -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {V : Finset (FinitePlace K)}
local notation "I" => kpTraceLinearIndex r V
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
set_option maxHeartbeats 2400000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
private local instance (S : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Ordered product of the standard spherical operators, using the involution
on the local algebra for an adjoint letter. -/
def kpTraceLinearWord (S : KPLinearIndex K r) (l : List Letter) :
    cuspidalRealizationClosure K r S.val →L[ℂ] cuspidalRealizationClosure K r S.val :=
  (l.map fun z =>
    let x := standardHeckeElement (padicField z.1.val) r z.2.1
    kpLinearClosureHecke S.val S.property z.1.val (if z.2.2 then star x else x)).prod

set_option hygiene false in
local notation "H" => Lp ℂ 2 (canonicalMeasure K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)))

variable (B : H →L[ℂ] H) (d : KPLinearIndex K r → ℝ) (t : ℝ)
  (hfix : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r,
    canonicalL2LocalAction K r v g (B x) = B x)

private theorem word_mul {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : L → E →L[ℂ] E) (T : E →L[ℂ] E) (a : L → ℂ) (h : ∀ z, Y z * T = a z • T)
    (l : List L) : (l.map Y).prod * T = (l.map a).prod • T := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, h, smul_smul,
      List.map_cons, List.prod_cons, mul_comm (a z)]

include hfix in
theorem kpTraceLinearWord_mul (S : KPLinearIndex K r) (l : List Letter) :
    kpTraceLinearWord S l * kpLinearCompression K r B S =
      (l.map (heckeLetters (kpLinearParameters r V (kpLinearClass S)))).prod •
        kpLinearCompression K r B S := by
  let T := kpLinearCompression K r B S
  let p := kpLinearParameters r V (kpLinearClass S)
  by_cases hz : T = 0
  · change _ * T = _ • T
    rw [hz, mul_zero]
    ext1 x
    simp
  have hf := kpLinearCompression_fixed B hfix S
  have hu := (kpLinearSupport_of_closure S.val S.property T hf hz).unitary
  let jMap := fun w : W => kpLinearPlaceMap K r w.val
  let hc := fun w : W => kpLinearClosureAction_continuous S.val S.property w.val
  let Y := fun z : Letter =>
    let x := standardHeckeElement (padicField z.1.val) r z.2.1
    kpLinearClosureHecke S.val S.property z.1.val (if z.2.2 then star x else x)
  have he (z : Letter) : Y z * T = heckeLetters p z • T := by
    obtain ⟨w, i, b⟩ := z
    let x := standardHeckeElement (padicField w.val) r i
    have hχ := kpSatakeEvaluation_spec (padicField w.val) (p w)
    have he := kpLinearHilbertHecke_mul (kpLinearClosureAction S.val S.property)
      (kpLinearClosureAction_norm S.val S.property) jMap hc S.val S.property
      (fun w => kpLinearClosureAction_separates S.val S.property w.val) T
      (fun w => kpLinearHilbertHecke_one_mul _ _ _ _ T w (hf w.val w.property)) w
      (if b then star x else x) hχ
    refine he.trans (congrArg (· • T) ?_)
    cases b
    · exact hχ i
    · exact ((hu w).bound_star hχ x).2.trans (congrArg (starRingEnd ℂ) (hχ i))
  exact word_mul Y T (heckeLetters p) he l

/-- The selected compression traces on the linear side of a word comparison. -/
def kpTraceLinearWordTrace (l : List Letter) : ℂ :=
  ∑' S : KPLinearIndex K r, if d S = t then
    operatorTrace (kpTraceLinearWord S l * kpLinearCompression K r B S) else 0

include hfix in
/-- Expansion of the ordered operator trace, allowing repeated places. -/
theorem kpTraceLinearWord_hasSum
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL))
    (l : List Letter) :
    HasSum (fun S : KPLinearIndex K r => if d S = t then
      operatorTrace (kpTraceLinearWord S l * kpLinearCompression K r B S) else 0)
      (kpTraceLinearWordTrace B d t l) ∧
    HasSum (fun i : I => kpLinearTraceWeight B d t i.val *
      (l.map (heckeLetters (kpLinearParameters r V i.val))).prod) (kpTraceLinearWordTrace B d t l) := by
  let E := fun w : W => padicField w.val
  let R := (l.map Prod.fst).toFinset
  obtain ⟨f, hf⟩ := exists_kpSphericalWordTest E l R (fun z hz =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))
  let c := fun A => kpLinearTraceWeight B d t A * (l.map (heckeLetters (kpLinearParameters r V A))).prod
  have hs : Summable c := by
    refine (kpLinearTraceWeight_summable_spherical B d t hfix hB R f).congr ?_
    intro A
    by_cases hz : kpLinearTraceWeight B d t A = 0
    · simp [c, hz]
    exact congrArg (kpLinearTraceWeight B d t A * ·)
      (hf _ (kpLinearTraceWeight_support B d t hfix A hz).unitary).symm
  have hz : ∀ A ∉ Set.range (kpLinearClass (K := K) (r := r)), c A = 0 := by
    intro A h
    unfold c
    rw [kpLinearTraceWeight_outside B d t A h, zero_mul]
  have he : HasSum (fun S : KPLinearIndex K r => if d S = t then
      operatorTrace (kpTraceLinearWord S l * kpLinearCompression K r B S) else 0) (∑' A, c A) := by
    have hinj : Function.Injective (kpLinearClass (K := K) (r := r)) := kpLinearIndex_injective K r
    refine ((hinj.hasSum_iff hz).mpr hs.hasSum).congr_fun ?_
    intro S
    simp only [Function.comp_apply, c, kpLinearTraceWeight_apply, kpTraceLinearWord_mul B hfix,
      operatorTrace_smul_any]
    split
    · exact mul_comm _ _
    · exact (zero_mul _).symm
  refine ⟨he.summable.hasSum, ?_⟩
  rw [show kpTraceLinearWordTrace B d t l = ∑' A, c A from he.tsum_eq]
  have hz' (A : PositiveRankCuspidalClass K) (h : A ∉ Set.range (Subtype.val : I → _)) : c A = 0 := by
    have hn : kpLinearTraceWeight B d t A = 0 := by
      by_contra hn
      exact h ⟨⟨A, kpLinearTraceWeight_support B d t hfix A hn⟩, rfl⟩
    simp [c, hn]
  exact (Subtype.val_injective.hasSum_iff hz').mpr hs.hasSum

end Langlands.KazhdanPatterson
