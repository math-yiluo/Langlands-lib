import Langlands.Endoscopy.CoTempered.GoodPartLift
import Langlands.Endoscopy.CoTempered.GoodPartSourceProof
import Langlands.Endoscopy.CoTempered.GoodPartStandardProof
import Langlands.Endoscopy.CoTempered.GoodPartHNTProof

/-! # Comparing the two inductions at the chosen occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet StandardModules
open scoped Classical

universe u v w i g r o a l t e

set_option maxHeartbeats 1800000 in
theorem goodPartLift : GoodPartLiftStatement.{u,v,w,i,g,r,o,a,l,t,e} := by
  intro W _ _ K B U R x y p q N M hp hq h Λ S ρ a b hn hm F J b₀ d D γ K₀ K₁
    z z' P hu j m₀ τ₀ c₀ h₀ hd hstd
  obtain ⟨hL,hR⟩ := h.deletions
  obtain ⟨⟨k,hk,_⟩,hkpair⟩ := (goodPartSource hL P.inducing).2 j.1
  refine ⟨k,hk,hkpair k hk,?_⟩
  intro m τ₁ h₁ C
  obtain ⟨hnat,⟨σ,hσ⟩,shift⟩ := goodPartStandard D P.left τ₁ C.T C.split
  have hσstd := (shift γ _ m _ P.head h₁ hk σ hσ).2
  obtain ⟨heq,he⟩ := hu _ _ _ _ _ h₀ hσstd
  have ht : C.T τ₀ ≠ 0 := by rwa [he]
  refine ⟨heq,ht,?_⟩
  subst m₀
  obtain ⟨all,source⟩ := goodPartSource hR P.ambient
  have induced (s : M.Summand ((B.packet q.residual).label k)) := all (M.matchOcc ⟨k,s⟩)
  choose A hA using induced
  have pair (s : M.Summand ((B.packet q.residual).label k))
      (r : N.Summand ((B.packet p.residual).label j.1)) (he' : A s = N.label _ r) :
      SamePairing B x y (N.matchOcc ⟨j.1,r⟩) (M.matchOcc ⟨k,s⟩) := by
    apply (source _).2
    rw [N.preserves, ← he']
    exact hA s
  have hv (c : (B.packet z').Occ) := goodPartStandard D P.right _ _ (C.splits c)
  have square : InductionSquare C.T C.H ((B.packet z').label ∘ C.L) C.V :=
    ⟨hnat,C.natural,C.exchange⟩
  have lift (s : M.Summand ((B.packet q.residual).label k)) (c : (B.packet z').Occ)
      (n : HalfMultisegment Λ) (hc : C.V ((B.packet z').label c) ((B.packet z).label c₀) ≠ 0)
      (hs : S.IsStandardModule (M.label _ s) n ((B.packet z').label c)) :
      S.IsStandardModule (A s) (n + S.positive d) ((B.packet z).label c₀) := by
    have hfull := hA s
    unfold InducesClass at hfull
    rw [M.preserves] at hfull
    exact ((hv c).2.2 γ _ n _ P.head hs hfull _ hc).2
  obtain ⟨s,c,hs,hv',ht',hm',_,ha,_,hr,_⟩ := goodPartHNT R hp hq S ρ a b hn hm j k m
    (S.positive d) τ₀ τ₁ h₀ h₁ c₀ hd hstd C.temp C.f C.V C.gen C.branch
    (fun i j => (hv i).1 _) C.T C.H C.L ht (C.support τ₀) C.lower square A
    (P.exchange k j.1 hk A hA) pair lift
  exact ⟨s,c,hs ▸ hA s,hv',ht',hm',ha,hr⟩

end Langlands.Endoscopy.CoTempered
