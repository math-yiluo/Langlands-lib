import Langlands.Endoscopy.CoTempered.InitialBranch

/-! # Jacquet and standard module comparisons in the initial branch -/

noncomputable section
set_option maxHeartbeats 3200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l s h j p z

private theorem InitialBranch.coeff {X : Type*} {A : Equiv.Perm X}
    {F G : Module.End ℕ (X →₀ ℕ)} (h : AubertDerivative A F G) (x y : X) :
    G (single x 1) y = F (single (A.symm x) 1) (A.symm y) := by
  rw [← aubertAction_apply A.symm _ y,h.symm,aubertAction_single]

private theorem InitialBranch.one {W : Type*} {φ : Multiset (W × ℕ)} {b : W}
    (h : b ∈ initialOnes φ) : (b,1) ∈ φ :=
  (Finset.mem_filter.mp h).2

theorem initialBranch : InitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} := by
  intro mvw moves packing project bounded V _ _ K B J Λ S R W _ ok c P T D M U N I Y
    hP hM H nobad extra zero isolated
  let := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  obtain ⟨standard,head⟩ := mvw S M.f H.twice H.mvw
  obtain ⟨move,mult⟩ := moves S M.f Y.N T U.symm N H.admissible Y.actual hM H.runs
  obtain ⟨segment,unitary⟩ := bounded T H.separate
  obtain ⟨previous,even⟩ := segment H.segment
  have hp : InitialPacking.Inputs S M.f N I T U.symm := by
    refine ⟨?_,?_,H.models⟩
    · intro σ hs b d hd ha
      obtain ⟨A,h,hz⟩ := H.absent σ hs b d hd ha
      exact first_zero_of_transfer A h hz σ.occ
    · intro σ b hb
      have L := H.line σ b hb
      exact (unitary b (I b) L.unitary L.packet).pair.restrict
  have models := packing S M.f T U.symm N I project standard H.supported H.fixed mult hp
  refine ⟨previous,⟨standard,models,move,fun _ _ _ _ => head _,Y,hP,nobad,even D.occ,?_,?_⟩⟩
  · intro b hb
    have L : InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T I b := by
      rcases hb with h₁ | ⟨rfl,hg,ho,ha⟩
      · apply H.line D.occ
        rw [D.param]
        exact InitialBranch.one h₁
      · exact extra hg ho ha
    have h := unitary b (I b) L.unitary L.packet
    exact ⟨h.zero,InitialBranch.coeff (zero b hb),h.pair.restrict⟩
  · intro b hb
    obtain ⟨h,rank⟩ := isolated b hb
    exact ⟨InitialBranch.coeff h,rank⟩

end Langlands.Endoscopy.CoTempered
