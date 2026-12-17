import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceCoordinates
import Langlands.Representation.Character.ProportionalSeparation

/-! # Detection from the infinite trace of a cuspidal summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Automorphic
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints GeneralLinearLocalChart
open ArchimedeanGL HarmonicAnalysis Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.CategoryTheory.MonObj Classical
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup kpLinearFactorsCuspidalComplete
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Global.FinitePlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "A" => AdelicGroupPoints K GLG
local notation "e" => adelicHomeomorph K (r+1)
local notation "M" => fun v : P => PlaceGroupPoints K GLG (.inr v)
private local instance (v : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r v

/-- A factored smooth compact kernel with nonzero trace on the infinite representation. -/
def HasKPInfiniteSourceTrace (S : KPLinearIndex K r) (fArch : ∀ w : V, (L) w → ℂ) : Prop :=
  ∃ g : SmoothCompactKernel K (r+1), RealizesKPSourceKernel fArch g ∧
    operatorTrace (kpLinearInfiniteOperator S g) ≠ 0

namespace HasKPInfiniteSourceTrace
variable {S : KPLinearIndex K r}
  {fArch : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
local notation "X" => cuspidalRealizationClosure K r S.val
local notation "R" => kpLinearClosureAction S.val S.property
local notation "D" => kpLinearFactors S

private theorem restricted_trace (Y : Finset P) (g : SmoothCompactKernel K (r+1))
    (f : ∀ v : P, SchwartzBruhat ((M) v)) :
    HasKPBlockTrace (fun x => ∫ y : A, kpLinearRestrictedTest Y g f y • (R) y x ∂Measure.haar)
      (operatorTrace (kpLinearCompression K r (kpLinearRestrictedAction Y g f) S)) := by
  have ht := (kpLinearCompression_hasSum K r _ (kpLinearRestrictedAction_traceClass Y g f)).1 S
  refine ⟨_,?_,ht,rfl⟩
  intro x
  have he : kpLinearRestrictedAction Y g f x.val =
      (X).subtypeₗᵢ (∫ y : A, kpLinearRestrictedTest Y g f y • (R) y x ∂Measure.haar) := by
    rw [← (X).subtypeₗᵢ.integral_comp_comm]
    rfl
  change (X).orthogonalProjectionOnto (kpLinearRestrictedAction Y g f x.val) = _
  rw [he]
  exact (X).orthogonalProjectionOnto_mem_subspace_eq_self _

/-- A nonzero infinite trace can be completed to a nonzero adelic trace by choosing
finite tests independently. All the omitted places have spherical lines. -/
theorem adelic (n : ℕ) [NeZero n] (h : HasKPInfiniteSourceTrace S fArch)
    (Y : Finset P) (hY : (D).bad ⊆ Y) :
    HasKPAdelicSourceTrace n S.val S.property (e).toMonoidHom (Measure.haar : Measure A) fArch Y := by
  obtain ⟨g,hg,hn⟩ := h
  choose f hf using fun v : P => CharacterSeparation.exists_distribution_ne_zero
    (localHaar K r v) ((D).admissible v) ((D).irreducible v)
  obtain ⟨a,ha⟩ := hg.restricted n Y f
  let T := kpLinearCompression K r (kpLinearRestrictedAction Y g f) S
  refine ⟨a,operatorTrace T,fun y hy => (hy ((e).surjective y)).elim,?_,?_⟩
  · have ht := (kpLinearCompression_hasSum K r _ (kpLinearRestrictedAction_traceClass Y g f)).1 S
    have hfixed : (D).HasFixedLinesOutside Y := fun p hp => (D).fixed_line p (fun hb => hp (hY hb))
    have he := kpLinearFactors_trace S Y g f (kpLinearRestrictedTest_integrable Y g f) ht
    rw [ite_eq_left hfixed] at he
    apply ne_of_eq_of_ne he
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (D).scale_pos.ne') hn)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hf p)
  · have he (y : A) : (e).symm ((e).toMonoidHom y) = y := (e).symm_apply_apply y
    have ha' (y : A) : kpTraceCentreCoordinates.linearTensor
        (kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)) (kpSourceFamily fArch Y a)
        ((e).toMonoidHom y) = kpLinearRestrictedTest Y g f y := congrFun ha y
    simp_rw [he,ha']
    exact restricted_trace (S := S) Y g f

end HasKPInfiniteSourceTrace
end Langlands.KazhdanPatterson
