import Langlands.Stabilization.Geometric.LeviLevelTransfer
import Langlands.Stabilization.Geometric.UnramifiedLeviTransferProof

/-! # The extension sum and excluded data by Proposition 8.1 -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace LeviCorrespondence.LevelProducts

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {E : Type r}
    {D : LeviExtensionSum.{r,u,r,u} E} {C : LeviCorrespondence G D}
    {X : UnramifiedLeviSystem.{r,u,r}} {R : D.Star} {d : D.Datum R}
    (P : C.LevelProducts X R d)

include P in
/-- The splitting of the extension sum in (10.12) for one index: the proper
extension sum is `I` minus the quasi-split correction. -/
private theorem local_eq (i : D.Index R d) : D.B R d i = C.I R d i -
    if G.toMultipleGroup.IsQuasiSplit then C.S R d i else 0 := by
  let := D.finiteExtension R d
  let := Fintype.ofFinite (D.Extension R d)
  let Q := G.toMultipleGroup.IsQuasiSplit ∧ P.distinguished
  let := Fintype.ofFinite (PLift Q)
  let f := fun e : X.Ext P.pair P.datum => X.coeff P.pair P.datum e *
    (P.product i).elim 0 (fun l => X.stableFunction (X.target P.pair P.datum e)
      (X.transport P.pair P.datum e l) * P.factor i)
  have hfull : C.I R d i = ∑ e, f e := by
    rw [P.ordinary]
    unfold f
    cases P.product i with
    | none => simp
    | some l =>
      simp only [Option.elim_some]
      rw [(unramifiedLeviTransfer X).2.2.2.1 P.pair P.datum P.model l,
        UnramifiedLeviSystem.endoscopicExpression, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => mul_assoc _ _ _
  have hproper : D.B R d i = ∑ t, f (P.full (.inl t)) := by
    rw [LeviExtensionSum.B, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun t _ => by rw [P.weight, P.proper]
  have hself : (∑ q : PLift Q, f (P.full (.inr q))) =
      if G.toMultipleGroup.IsQuasiSplit then C.S R d i else 0 := by
    by_cases h : Q
    · rw [ite_eq_left h.1, ← finsum_eq_sum_of_fintype, finsum_eq_single _ (PLift.up h)]
      · unfold f
        rw [P.unit, one_mul, P.self (PLift.up h)]
      · exact fun q hq => (hq (Subsingleton.elim _ _)).elim
    · have hz : (∑ q : PLift Q, f (P.full (.inr q))) = 0 :=
        Finset.sum_eq_zero fun q _ => (h q.down).elim
      rw [hz]
      split
      · rename_i hg
        exact (P.other hg (fun hd => h ⟨hg,hd⟩) i).symm
      · rfl
  rw [eq_sub_iff_add_eq, hproper, ← hself, hfull, ← P.full.sum_comp f, Fintype.sum_sum_type]

end LeviCorrespondence.LevelProducts

theorem leviLevelTransfer : LeviLevelTransferStatement.{u,v,w,r} := by
  intro X
  constructor
  · intro F _ _ G E D C h
    constructor
    · exact fun R d i => (h R d).some.local_eq i
    · intro R hR d i
      obtain ⟨P⟩ := h R d
      rw [P.ordinary, P.missing hR]
      cases P.product i <;> simp
  · intro F _ _ _ A S Y U rM g H
    refine ⟨H.transfer, H.other, H.elliptic, ?_, H.smaller, H.large, H.ordinary,
      H.proper, H.identity⟩
    intro x hx d l hd
    obtain ⟨p,m,hm,⟨model⟩,l',hl⟩ := H.ramified x hx d l hd
    exact hl.trans (((unramifiedLeviTransfer X).2.2.2.1 p m model l').trans
      ((unramifiedLeviTransfer.{r,u,r,u,u,u} X).2.2.2.2 p m hm l'))

end Langlands.Stabilization.Geometric
