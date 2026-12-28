import Langlands.Endoscopy.CoTempered.InitialReconstruction
import Langlands.Endoscopy.CoTempered.Initial.Table
import Langlands.Endoscopy.CoTempered.InitialBoundedProof
import Langlands.Endoscopy.CoTempered.InitialCutProof
import Langlands.Endoscopy.CoTempered.InitialTowerProof
import Langlands.Endoscopy.CoTempered.InitialMVWProof
import Langlands.Endoscopy.CoTempered.InitialMovesProof
import Langlands.Endoscopy.CoTempered.InitialTranspositionsProof
import Langlands.Endoscopy.CoTempered.InitialNestedProof
import Langlands.Endoscopy.CoTempered.InitialOrderingProof
import Langlands.Endoscopy.CoTempered.InitialZeroTailProof

/-! # Reconstruction from full induction and the negative word -/

noncomputable section
set_option maxHeartbeats 3200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR ECR.NegativePacking Packet Finsupp
open InitialLanglands
open scoped Classical

universe g r i o w t v k l u h j p z
namespace InitialReconstruction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
    {T : JacquetTable B W} {U : Equiv.Perm (TableIrr B)}
    {N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)} {R : InitialTower.System J}
    {q a : TableIrr B} {b : W} {m y : ℕ}

omit [DecidableEq W] in
private theorem leading (M : Word S f N R q a b m y) (move : Moves S f N) (i t)
    (occ : Occurs q.2 (M.D 0 ((i+1,i+1) :: t))) : N b (2*i+3) (single q 1) ≠ 0 := by
  obtain ⟨j,hj⟩ := occ
  have hn : Nontrivial (M.D 0 ((i+1,i+1) :: t)) := by
    by_contra! h
    exact hj (by ext x; exact Subsingleton.elim _ _)
  obtain ⟨L⟩ := M.front i t hn
  let _ : ((B.Y.group q.1).model q.2).representation.IsIrreducible := q.2.val.exists_eq.choose_spec.choose
  have hi := (Representation.IsIrreducible.injective_or_eq_zero j).resolve_right hj
  have hL : Listed S f q (halfPoint b (2*i+3) :: L.tail) a.2 :=
    ⟨L.m,L.L,L.order,L.stages.toIntertwiningMap.comp j,L.stages.injective.comp hi⟩
  obtain ⟨c,hc,_⟩ := move.remove q _ a.2 L.tail b (2*i+3) (by omega) hL
  intro h
  have hc' := hc c
  rw [h,single_eq_same] at hc'
  exact Nat.not_succ_le_zero _ hc'

omit [DecidableEq W] in
private theorem full (M : Word S f N R q a b m y) (move : Moves S f N)
    (shape : InitialNested.At S a) : Nonempty (InitialPacking.Models S f N R.A q a b m y) := by
  refine ⟨⟨M.D,initialTranspositions M.products,leading M move,M.project,?_⟩⟩
  intro hy L x hs he
  have hn := shape L x hs
  obtain ⟨Y⟩ := M.packed hy L x hs hn
  exact initialZeroTail initialOrdering hn hs he Y

private theorem build (H : Inputs.{g,r,i,o,w,t,v,k,l,u,h,j,p,z} S f T U N R)
    (C : InitialTower.Comparison.{t,v,k,i,g,r,o,w,u,l} R N)
    (move : Moves S f N) (σ τ : TableOcc B) (b : W) (m y : ℕ)
    (hs : InitialReduced T.system σ) (ht : InitialReduced T.system τ)
    (hb : (b,1) ∈ T.system.param σ) (hc : (T.system.param τ).count (b,1) ≤ 1) (hlen : 0 < m + y)
    (stop : (N b 1 ^ (m+1)) (single (U.symm σ.code) 1) = 0)
    (hit : ascentJacquet N b m y (single (U.symm σ.code) 1) (U.symm τ.code) ≠ 0)
    (shape : InitialNested.At S (U.symm τ.code)) :
    Nonempty (InitialPacking.Models S f N (kept R) (U.symm σ.code) (U.symm τ.code) b m y) := by
  have line := H.line σ b hb
  have present := line.present σ hb
  have bound := (line.family σ present).bound (InitialCut.point T σ)
  have he : R.useAt b (B.index (U.symm σ.code).1) := by rw [H.preserve]; exact present
  have hcap : (B.index (U.symm σ.code).1).degree ≤ R.cap := by rw [H.preserve]; exact bound
  obtain ⟨M⟩ := H.models σ τ b m y hs ht hb hc hlen stop hit (C.route b m y _ _ hit).1
  obtain ⟨Y⟩ := full M move shape
  exact C.models S f H.levi b m y _ _ he hcap hit Y

end InitialReconstruction
open InitialReconstruction

theorem initialReconstruction : InitialReconstructionStatement.{g,r,i,o,w,t,v,k,l,u,h,j,p,z} := by
  intro proj V _ _ K B W dec E _ _ J Λ S f T U N R H
  have hdec : dec = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst dec
  have cut := initialCut.{max (g+1) (r+1) v,w,t,v,k,i,g,r,o,h,j,p}
  have C := initialTower.{t,v,k,i,g,r,o,w,u,l} R N H.actual (fun b => cut.1 (InitialTower.data R b))
  have L (σ : TableOcc B) (b : W) (hb : (b,1) ∈ T.system.param σ) :
      InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T (kept R) b :=
    cut.2.2 T (InitialTower.data R) b (H.line σ b hb)
  have support (σ : TableOcc B) (b : W) (hb : (b,1) ∈ T.system.param σ) :
      InitialSupported T.system T.spectrum.code b (T.jac b 1) (kept R b) :=
    (initialBounded T H.separate).2 b (kept R b) (L σ b hb).unitary (L σ b hb).packet
  obtain ⟨move,mult⟩ := initialMoves S f J T U.symm N H.admissible H.actual H.moves H.runs
  have standard := (initialMVW S f H.twice H.mvw).1
  have K' : InitialNested.Inputs S f T U.symm N (kept R) := by
    refine ⟨T.initialCriterion,H.odd,?_,?_,?_,?_⟩
    · intro σ hs b hc
      have hb := Multiset.count_pos.mp (lt_of_lt_of_le (show 0 < 2 by decide) hc)
      exact ⟨(support σ b hb).zero,(H.zero σ hs b hc).symm⟩
    · intro σ hs b d hd ha
      obtain ⟨A,h,hz⟩ := H.absent σ hs b d hd ha
      exact first_zero_of_transfer A h hz σ.occ
    · intro σ b hb
      exact (support σ b hb).pair.restrict
    · intro σ τ b m y hs ht hb _
      exact build H C move σ τ b m y hs ht hb
  obtain ⟨shape,pack⟩ := initialNested S f T U.symm N (kept R) proj standard H.supported H.fixed mult K'
  refine ⟨shape,⟨H.twice,H.mvw,H.admissible,H.runs,H.supported,H.fixed,H.absent,H.separate,
    H.segment,L,pack.models⟩,?_⟩
  intro b h
  exact (C.commute b U.symm H.preserve h.symm).symm

end Langlands.Endoscopy.CoTempered
