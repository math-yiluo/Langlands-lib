import Langlands.Endoscopy.CoTempered.InitialBranchOnSupport
import Langlands.Endoscopy.CoTempered.Initial.SupportedFactors
import Langlands.Endoscopy.CoTempered.InitialMVWProof
import Langlands.Endoscopy.CoTempered.InitialMovesProof
import Langlands.Endoscopy.CoTempered.InitialBoundedProof
import Langlands.Endoscopy.CoTempered.InitialPackingProof
import Langlands.Endoscopy.CoTempered.InitialLanglandsProof
import Langlands.Endoscopy.CoTempered.StarShapeProof
import Langlands.Endoscopy.Parameter.ArthurBlocksProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.Parameter.WeilSpectrumProof

/-! # The almost supercuspidal branch with splitting on induction support -/

noncomputable section
set_option maxHeartbeats 3200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l s h j p z
open InitialOnSupport InitialOrdinary

private theorem InitialOnSupport.coeff {X : Type*} {A : Equiv.Perm X}
    {F G : Module.End ℕ (X →₀ ℕ)} (h : AubertDerivative A F G) (x y : X) :
    G (single x 1) y = F (single (A.symm x) 1) (A.symm y) := by
  rw [← aubertAction_apply A.symm _ y,h.symm,aubertAction_single]

theorem initialBranchOnSupport : InitialBranchOnSupportStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} := by
  intro project V _ _ K B J Λ S R W inst ok c P T D M U N I Y hP hM H nobad extra zero isolated
    pres cat act labels ambient
  have hinst : inst = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst inst
  let := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  obtain ⟨standard,head⟩ := initialMVW S M.f H.twice H.mvw
  obtain ⟨move,mult⟩ := initialMoves S M.f Y.N T U.symm N H.admissible Y.actual hM H.runs
  obtain ⟨segment,unitary⟩ := initialBounded.{w,t,v,k,i,g,max g r,o,h,j,p} T H.separate
  obtain ⟨previous,even⟩ := segment H.segment
  have hp : InitialPacking.Inputs S M.f N I T U.symm := by
    refine ⟨?_,?_,H.models⟩
    · intro σ hs b d hd ha
      obtain ⟨A,h,hz⟩ := H.absent σ hs b d hd ha
      exact first_zero_of_transfer A h hz σ.occ
    · intro σ b hb
      have L := H.line σ b hb
      exact (unitary b (I b) L.unitary L.packet).pair.restrict
  have models := initialPacking S M.f T U.symm N I project standard H.supported H.fixed mult hp
  refine ⟨previous,?_⟩
  intro hπ
  obtain ⟨O,hA,hN,hI,read,setup⟩ := initialLanglands S M.f T U.symm N I ⟨D.occ⟩ standard models
  subst N I
  obtain ⟨⟨emb,opp⟩,pull⟩ := setup move
  have ha (x : TableOcc B) : O.A x.code = tableDualCode D.dual x := by
    rw [hA]
    exact act _ _
  have hq : U.symm D.occ.code = initialInducingCode c :=
    JacquetHead.preimage act D.assigned c.T.inducingOcc
  have hd : tableDualCode D.dual D.occ = initialInducingCode c := by
    rw [← ha,hA,hq]
  have hg : B.Y.group D.occ.code.1 = c.X.D.inducing.group := by
    rw [c.T.inducing]
    exact congrArg B.Y.group (congrArg Sigma.fst hd)
  have he : HEq ((B.Y.group D.occ.code.1).model (D.dual.dual _ D.occ.code.2)) c.X.D.π₀ := by
    change HEq _ c.X.D.inducing.rep
    rw [c.T.inducing]
    have aux (p q : TableIrr B) (eq : p = q) :
        HEq ((B.Y.group p.1).model p.2) ((B.Y.group q.1).model q.2) := by subst q; rfl
    exact aux _ _ hd
  have lines : Lines c T O := by
    constructor
    · intro b hb
      have L : InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T O.ind b := by
        rcases hb with h₁ | ⟨rfl,good,ho,ha⟩
        · apply H.line D.occ
          rw [D.param]
          exact mem_initialOnes.mp h₁
        · exact extra good ho ha
      have h := unitary b (O.ind b) L.unitary L.packet
      refine ⟨h.zero,?_,h.pair.restrict⟩
      rw [hA]
      exact InitialOnSupport.coeff (zero b hb)
    · intro b hb
      obtain ⟨comm,rank⟩ := isolated b hb
      rw [hA]
      exact ⟨comm.symm,rank⟩
  have hr : InitialReduced T.system D.occ := by
    refine initialTableReduced.{u,g,max g r,i,o,w,t,v,k,a,l,s,0} c P T D previous O.A O.neg
      (InitialOnSupport.dual T O) ?_ ?_ hπ
    · have hpar : T.spectrum.param D.occ = c.X.φ₀ := D.param
      rw [← hpar]
      intro b d hd hm hk hev hv
      obtain ⟨top⟩ := T.top D.occ b d hd hm
      exact even D.occ b d hd hm hk hev (top.none_iff.mp hv)
    · let := LocalGroup.isNonarchimedean c.X.D.inducing.group
      intro b d hd hm
      change JacquetExpansion _ _ _ _ _ (O.neg b d (single (O.A D.occ.code) 1))
      rw [ha]
      exact Y.expansion _ (G := c.X.D.inducing.group) P _ hg hP he hπ b d hd hm (c.blocks.dim_pos hm)
  have hi : O.ReadsAt S M.f (initialInducingCode c) := hq ▸ read D.occ
  obtain ⟨hs,hres⟩ := readInducing c T O hi
  have key : (O.res (initialInducingCode c)).key = c.mark.ordinary.key := by
    let x := O.res (initialInducingCode c)
    exact congrArg TableOcc.key (T.code (show x.code = (TableOcc.mk c.mark.ordinary.key
      c.mark.ordinary.temp (nobad _ _ _ c.mark.ordinary.temp hres) c.mark.ordinary.occ).code from hres))
  have hq' : O.A D.occ.code = initialInducingCode c := (ha _).trans hd
  obtain ⟨F,⟨G⟩⟩ := factors c T D O lines hr arthurBlocks starShape directSumL pres
    (labels _ c.mark.ordinary.temp _).some M (by rw [show O.A (T.spectrum.code D.occ) = _ from hq']; exact key)
    (by rw [show O.A (T.spectrum.code D.occ) = _ from hq']; exact hs)
  refine checkWithFactors c.blocks tensorBlocks blockGamma WeilSpectrumProof.weilSpectrumStatement_holds
    blockLambda F G (fun b d h1 hd => Nat.odd_iff.mpr (c.lengthParity b d 1 hd h1)) ?_
  intro good
  let Z := (ambient good).some
  have hπ' : U.symm (Z.dual c.y.2).code = initialAmbientCode c := by
    unfold initialAmbientCode
    rw [c.mark.ambient]
    exact JacquetHead.preimage act Z.assigned _
  have hval : O.A Z.initial.occ.code = initialAmbientCode c := by
    have hh : Z.initial.occ = Z.dual c.y.2 := by
      unfold InitialAmbientRow.occ JacquetAmbient.dual
      rw [c.mark.ambient]
      rfl
    rw [hh,hA,hπ']
  have readπ : O.ReadsAt S M.f (initialAmbientCode c) := hπ' ▸ read (Z.dual c.y.2)
  exact InitialOnSupport.sign c T D O lines previous hr good Z.initial hval M hq' hi readπ
    (fun _ _ _ => pull _ (head _)) opp cat (labels _ c.T.temp _).some
    (nobad _ _ _ c.T.temp (readAmbient c T O readπ).2)

end Langlands.Endoscopy.CoTempered
