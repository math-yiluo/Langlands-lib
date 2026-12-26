import Langlands.Endoscopy.CoTempered.StarInitialBranch
import Langlands.Endoscopy.CoTempered.StarInitialRowsProof
import Langlands.Endoscopy.CoTempered.InitialLanglandsProof

/-! # Constructing the two initial rows from standard modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp InitialLanglands
open scoped Classical

universe u g r i o w t v k a l s q

set_option maxHeartbeats 2200000 in
theorem starInitialBranch : StarInitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,q} := by
  intro V _ _ K B J Λ S R W inst ok c P T D M U N I pres prev cat act labels ambient hc hπ
  have hinst : inst = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst inst
  obtain ⟨H⟩ := hc hπ
  obtain ⟨O,hA,hN,hI,read,hM⟩ := initialLanglands S M.f T U.symm N I ⟨D.occ⟩ H.standard H.models
  subst N I
  obtain ⟨⟨emb,opp⟩,pull⟩ := hM H.moves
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
  refine starInitialRows.{u,g,r,i,o,w,t,v,k,a,l,s,q} c P T D D.dual pres prev rfl hg he ?_ hπ
  intro _
  have hz (b : W) (h : b ∈ initialOnes c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀) :
      O.AtZero b := by
    obtain ⟨high,dual,res⟩ := H.zero b h
    exact ⟨high, hA.symm ▸ dual, res⟩
  have hiso (b : W) (h : b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
      (∀ d, (b,d) ∉ c.X.φ₀)) : O.Isolated b := by
    obtain ⟨dual,rank⟩ := H.isolated b h
    exact ⟨hA.symm ▸ dual,hA.symm ▸ rank⟩
  refine ⟨⟨O,⟨H.negative,H.parabolics,ha _,H.even,fun b hb => hz b (.inl hb),
    fun b hb => hiso b (.inl hb)⟩,M,(labels _ c.mark.ordinary.temp _).some,?_,?_,?_⟩⟩
  · rw [← hq]
    exact read _
  · intro x y i ht eq
    exact congrArg TableOcc.key (T.code (show x.code =
      (TableOcc.mk y ht (H.nobad x y i ht eq) i).code from eq))
  · intro good
    let Z := (ambient good).some
    refine ⟨Z,ha _,fun _ => cat,fun _ => (labels _ c.T.temp _).some,?_,emb,fun _ => opp,
      fun h h₁ h₂ => pull _ (H.head good h h₁ h₂),
      fun hn hb => hz _ (.inr ⟨rfl,good,hn,hb⟩),fun hn hb => hiso _ (.inr ⟨rfl,good,hn,hb⟩)⟩
    intro _
    have hπ' : U.symm (Z.dual c.y.2).code = initialAmbientCode c := by
      unfold initialAmbientCode
      rw [c.mark.ambient]
      exact JacquetHead.preimage act Z.assigned _
    rw [← hπ']
    exact read _

end Langlands.Endoscopy.CoTempered
