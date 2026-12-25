import Langlands.Endoscopy.CoTempered.StarBaseLabels
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.BlockRealization

/-! # The normalized trace detects the common Weil base -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.AubertFamily Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open StarFieldModels
open scoped Classical
universe u g r i o t v k s w

namespace StarBases
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    {M : StarFieldModels P B} {x : Key K}

private theorem character (d : M.TrivialDeligne x) (j : (B.P x).I) (z : x.G.Weil) :
    starBaseTrace B x j z = (weilBlock d (good_mem x j)).weil.val.representation.character
      (M.models.weil x.G x.field_eq z) := by
  let b := (B.P x).block j
  let v := M.models.weil x.G x.field_eq z
  let n : ℕ+ := ⟨_,B.C.arthurPos b⟩
  have he : Matrix.trace ((B.block x.G x.field_eq b).val ((z,1),1)).val =
      Matrix.trace ((M.rep b).val ((v,1),1)).val := by
    simpa only [v,MulEquiv.symm_apply_apply] using M.models.trace x.G x.field_eq b v 1 1
  have ht : (weilBlock d (good_mem x j)).weil.val.representation.character v =
      Matrix.trace ((M.first b).val (v,1)).val := by
    rw [first_eq d (good_mem x j) v 1]
    exact Matrix.trace_toLin'_eq _
  have hn : Matrix.trace (GlobalGL.arthurHom n 1).val = (n.val : ℂ) := by simp
  unfold starBaseTrace
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (B.C.arthurPos _).ne')).mpr
  rw [he, ht]
  change _ = _ * (n.val : ℂ)
  refine Eq.trans ((finProdFinEquiv (m := B.C.lDim b) (n := B.C.arthurDim b)).sum_comp
    (fun i => ((M.rep b).val ((v,1),1)).val i i)).symm ?_
  rw [← hn, Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => M.tensor b (v,1) 1 i i k k

private theorem base_iff (d : M.TrivialDeligne x) (j k : (B.P x).I) :
    (weilBlock d (good_mem x j)).base = (weilBlock d (good_mem x k)).base ↔
      starBaseTrace B x j = starBaseTrace B x k := by
  let X := weilBlock d (good_mem x j)
  let Y := weilBlock d (good_mem x k)
  constructor
  · intro he
    obtain ⟨f⟩ := (basisOf_eq_iff X.weil X.simple Y.base).mp he
    obtain ⟨g⟩ := (basisOf_eq_iff Y.weil Y.simple Y.base).mp rfl
    funext z
    rw [character d j, character d k]
    exact congrFun ((traceFunction_eq_of_equiv f).trans (traceFunction_eq_of_equiv g).symm)
      (M.models.weil x.G x.field_eq z)
  · intro he
    have eq := weilConstituents_of_trace X.weil ({()} : Multiset Unit) (fun _ => Y.weil) (by
      intro v
      obtain ⟨z,rfl⟩ := (M.models.weil x.G x.field_eq).surjective v
      simpa only [Multiset.map_singleton, Multiset.sum_singleton] using
        (character d j z).symm.trans ((congrFun he z).trans (character d k z)))
    simpa [weilConstituents_irreducible X.weil X.simple,
      weilConstituents_irreducible Y.weil Y.simple, WeilArthurBlock.base] using eq

private theorem same_base {y : Key K} {b e : B.C.Block}
    (d : M.TrivialDeligne x) (f : M.TrivialDeligne y) (hb : b ∈ (B.P x).blocks)
    (he : e ∈ (B.P y).blocks) (h : b = e) :
    (weilBlock d hb).base = (weilBlock f he).base := by
  subst e
  rfl

end StarBases

theorem starBaseLabels : StarBaseLabelsStatement.{u,g,r,i,o,t,v,k,s,w} := by
  intro V _ _ K B n U P M A H
  constructor
  · refine ⟨⟨A,?_,?_⟩,rfl⟩
    · intro x h c j k
      rw [← H.names.injective.eq_iff, H.label, H.label]
      exact StarBases.base_iff (H.trivial x h c) j k
    · intro x h c y l e j k hjk
      apply H.names.injective
      rw [H.label, H.label]
      exact StarBases.same_base (H.trivial x h c) (H.trivial y l e) (good_mem x j) (good_mem y k) hjk
  · rintro surj W ⟨f⟩
    exact ⟨(f.trans (Equiv.ofBijective H.names ⟨H.names.injective,surj⟩).symm).toEmbedding⟩

end Langlands.Endoscopy.CoTempered
