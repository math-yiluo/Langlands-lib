import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable

/-! # Selection on a projected Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection
open scoped Classical
universe u g r i o w t v k a l h f s
open MixedComponentSelectionTable

/-- Two indices within the same family as `G` lie in the same family. -/
private theorem family_of_within {Q : Type t} {G H J : Index Q} (h : Within G H) (e : Within G J) :
    H.SameFamily J := by
  have h₁ := h.1
  have e₁ := e.1
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

set_option maxHeartbeats 4200000 in
/-- The bounded calculation applied to the projected induction proves both assertions
of `MixedComponentSelectionTableStatement`. -/
theorem mixedComponentSelectionTable : MixedComponentSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s} := by
  intro bounded projection V grp top K B W dec E fld topE T H A G I sys
  obtain ⟨kept,laws⟩ := projection T H G sys.actual sys.step
  have mem (ξ : TableOcc B) : A.mem ξ ↔ keep G ξ.code := (sys.family ξ).trans (kept ξ).symm
  let I' := cut (keep (B := B) G) I
  have build {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (σ : TableOcc B)
      (hs : A.mem σ) (hp : σ.param T.L = φ) (hc : C.CaseC) (Z : MixedSelectionTable.Segment T H A C σ I) :
      (∀ ξ, JacquetOccurrence.Outside T C.ρ ξ) ∧
      ∃ D : MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r} T.spectrum C σ I',
        D.scope = A ∧ MixedString.FamilyData T.spectrum C σ I' D := by
    refine bounded T H A C σ I' Z.Y sys.actual sys.missing hs hp hc sys.sep Z.simple ?_ ?_
    · intro l s b τ hm hd hb ha hB hτ
      obtain ⟨M⟩ := Z.models l s b τ hm hd hb ha hB hτ
      refine ⟨{ M with column := ?_ }⟩
      intro π h
      dsimp only [I']
      rw [(laws C.ρ C.d).inside _ _ ((mem π.val).mp π.property)]
      exact M.column π h
    · intro e he ht hr
      obtain ⟨cus,comm⟩ := Z.higher e he ht hr
      exact ⟨cus,(laws C.ρ e).commutes I comm⟩
  constructor
  · intro φ p C σ hs hp hc Z
    obtain ⟨_,tail,_⟩ := build C σ hs hp hc Z
    exact ⟨tail⟩
  intro J Λ S R ok c C dual hρ hg x y z d D hc Z
  obtain ⟨outside,tail,sc,higher⟩ := build C D.swap.occ ((sys.family _).mpr D.start) D.swap.param hc Z
  have standard : Agrees (T := T) D.fiber D.F I' := by
    intro j
    dsimp only [I']
    rw [(laws C.ρ C.d).inside _ _ ((kept (D.fiber.occ j)).mpr D.base)]
    exact D.standard j
  refine ⟨⟨tail,higher,sc,?_,?_,standard,sys.reads.factors D.fiber D.F I' standard,
    ?_,?_,?_,outside,laws C.ρ⟩⟩
  · intro v
    rw [D.source]
    exact Sigma.ext (B.unique ((B.group_eq y).trans (D.same.trans (B.group_eq x).symm)))
      (D.duality v).symm
  · intro τ ht he
    rw [sc] at ht
    have eq := sys.keys τ.key z τ.tempered D.fiber.tempered τ.good D.fiber.good
      (family_of_within ((sys.family _).mp ht) D.base) (he.trans D.blocks.symm)
    rcases τ with ⟨y',_,_,j⟩
    change y' = z at eq
    subst y'
    exact ⟨j,rfl⟩
  · intro τ hτ
    refine ((B.Y.group τ.code.1).componentTempered_iff_modCenter ?_ _).mp (sys.tempered τ)
    rcases hτ with he | high
    · rw [he]
      exact D.ordinary
    · intro ha
      change 2 < (B.index (B.P τ.key).group).degree at high
      rw [B.group_eq] at high
      exact (not_le.mpr high) (sys.binary τ.key ha)
  · rw [sc]
    exact mem
  · intro τ u h
    rw [sc]
    exact (mem τ).mpr ((laws C.ρ C.d).support I _ u h)

end Langlands.Endoscopy.CoTempered
