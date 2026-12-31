import Langlands.Stabilization.Global.DihedralInterpolation
import Langlands.Representation.RealReductive.UnitaryTraceSeparation
import Langlands.Representation.Archimedean.UnitaryTraceDetection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separation by translated products of local test operators -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.RealReductive Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean MeasureTheory

namespace Langlands.Stabilization.Global

universe k z

namespace TestAction

variable {H : Type} [Group H] [TopologicalSpace H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}

private theorem trace_eq (T U : TestAction.{z} M Q) (he : T.hilbert.IsEquivalent U.hilbert)
    (p : Q) : operatorTrace (U.act p) = operatorTrace (T.act p) := by
  let := M.measurable
  obtain ⟨e,he⟩ := he
  let E : T.V ≃L[ℂ] U.V := e
  have h : U.act p = (E.toContinuousLinearMap.comp (T.act p)).comp E.symm.toContinuousLinearMap := by
    ext x
    change U.act p x = E.toContinuousLinearMap (T.act p (E.symm x))
    rw [U.integrated, T.integrated, ← E.toContinuousLinearMap.integral_comp_comm (T.integrable p _)]
    apply integral_congr_ae
    filter_upwards with g
    rw [map_smul]
    change _ = p.val g • e (T.hilbert.action g (e.symm x))
    rw [he]
    exact congrArg (fun y : U.V => p.val g • U.π g y) (E.apply_symm_apply x).symm
  have h' : E.symm.toContinuousLinearMap.comp E.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ T.V := ContinuousLinearMap.ext fun x => E.symm_apply_apply x
  rw [h, (operatorTraceCyclicity _ _ _ _ _ (T.traceClass p)).2.2, h', ContinuousLinearMap.comp_id]

private def functional (T : TestAction.{z} M Q) : Q →ₗ[ℂ] ℂ where
  toFun := fun p => operatorTrace (T.act p)
  map_add' := by
    intro p q
    let := M.measurable
    have h : T.act (p+q) = T.act p + T.act q := by
      ext x
      rw [add_apply, T.integrated, T.integrated, T.integrated]
      simp only [Submodule.coe_add, Pi.add_apply, add_smul]
      exact integral_add (T.integrable p x) (T.integrable q x)
    rw [h, operatorTrace_add _ _ (T.traceClass p) (T.traceClass q)]
  map_smul' := by
    intro c p
    let := M.measurable
    have h : T.act (c • p) = c • T.act p := by
      ext x
      rw [smul_apply, T.integrated, T.integrated, ← integral_smul]
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_assoc]
    rw [h, operatorTrace_smul _ _ (T.traceClass p)]
    rfl

private theorem rotate {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (A B : V →L[ℂ] V) (h : IsTraceClass A) :
    operatorTrace (A ∘L B ∘L A.adjoint) = operatorTrace (B ∘L A.adjoint ∘L A) := by
  have ht := isTraceClass_postcomp A.adjoint B (isTraceClass_adjoint _ h)
  simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_assoc] using
    (operatorTraceCyclicity V V (B ∘L A.adjoint) A (ContinuousLinearMap.id ℂ V) ht).2.2

variable {I : Type k} [Fintype I] (T : I → TestAction.{z} M Q)

private theorem independent (hu : ∀ i, (T i).PreservesInner)
    (hi : ∀ i, IsTopologicallyIrreducible (T i).π)
    (he : Pairwise (fun i j => ¬ (T i).hilbert.IsEquivalent (T j).hilbert))
    (hc : ClosedUnderProducts T) (c : I → ℂ)
    (h : ∀ p, ∑ i, c i * (T i).functional p = 0)
    (a : I) (p : Q) (hp : (T a).act p ≠ 0) : c a = 0 := by
  let A (i : I) := (T i).act p
  let B (i : I) := c i • ((A i).adjoint ∘L A i)
  have hA (i : I) : IsTraceClass (A i) := (T i).traceClass p
  have hG (i : I) := isTraceClass_postcomp (A i) (A i).adjoint (hA i)
  have hB (i : I) : IsTraceClass (B i) := isTraceClass_smul _ _ (hG i)
  have hsum (g : H) : (∑ i, operatorTrace ((T i).π g ∘L B i)) = 0 := by
    obtain ⟨q,hq⟩ := hc p g
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (h q)
    change operatorTrace ((T i).π g ∘L (c i • ((A i).adjoint ∘L A i))) =
      c i * operatorTrace ((T i).act q)
    rw [ContinuousLinearMap.comp_smul, operatorTrace_smul _ _
      (isTraceClass_postcomp _ _ (hG i)), hq, rotate _ _ ((T i).traceClass p)]
  have hz : B a = 0 := by
    by_contra hn
    obtain ⟨g,hg⟩ := unitaryTraceDetection H (T a).V (T a).π (hu a) (hi a) (B a) (hB a) hn
    exact hg (HilbertRepresentation.operatorTrace_comp_eq_zero_of_sum_eq_zero
      (fun i => (T i).hilbert) hu hi (fun i j hij => he hij) B hB hsum a g)
  exact (smul_eq_zero.mp hz).resolve_right
    (fun h0 => hp (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp h0))

private theorem interpolate (hu : ∀ i, (T i).PreservesInner)
    (hi : ∀ i, IsTopologicallyIrreducible (T i).π)
    (he : Pairwise (fun i j => ¬ (T i).hilbert.IsEquivalent (T j).hilbert))
    (hc : ClosedUnderProducts T) (a : I) (p : Q) (hp : (T a).act p ≠ 0) :
    ∃ q : Q, ∀ i, operatorTrace ((T i).act q) = if i = a then 1 else 0 := by
  let Φ := LinearMap.pi (fun i => (T i).functional)
  let δ (j : I) : I → ℂ := fun i => if i = j then 1 else 0
  suffices δ a ∈ Φ.range by
    obtain ⟨q,hq⟩ := this
    exact ⟨q, fun i => congrFun hq i⟩
  by_contra hn
  obtain ⟨l,hl,h0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine hl (independent T hu hi he hc (fun i => l (δ i)) ?_ a p hp)
  intro q
  have hsum : ∑ i, (T i).functional q • δ i = Φ q := by
    ext j
    simp [δ, Φ, Finset.sum_apply]
  have hq : l (Φ q) ∈ Φ.range.map l := ⟨Φ q, ⟨q,rfl⟩,rfl⟩
  rw [h0, Submodule.mem_bot] at hq
  rw [← hsum, map_sum] at hq
  simpa only [map_smul, smul_eq_mul, mul_comm] using hq

end TestAction

theorem dihedralInterpolation : DihedralInterpolationStatement.{k,z} := by
  intro F _ _ X S f R hu hc
  constructor
  · intro hs v
    constructor
    · intro a b hab he
      obtain ⟨q,hq⟩ := hs v a
      have h := TestAction.trace_eq _ _ he q
      change R.localTrace v b q = R.localTrace v a q at h
      simp [hq, Ne.symm hab] at h
    · intro a
      obtain ⟨q,hq⟩ := hs v a
      refine ⟨q, fun h => ?_⟩
      have ha := hq a
      simp [Dihedral.PacketTest.localTrace, h, operatorTrace_zero] at ha
  · intro h v a
    obtain ⟨p,hp⟩ := (h v).2 a
    exact TestAction.interpolate (R.rep v) (hu v) (R.irreducible v) (h v).1 (hc v) a p hp

end Langlands.Stabilization.Global
