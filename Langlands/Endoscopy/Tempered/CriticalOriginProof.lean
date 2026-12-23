import Langlands.Endoscopy.Tempered.CriticalOriginStatement

/-! # Identifying the packet fiber of both lifts -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q

set_option maxHeartbeats 1000000 in
theorem criticalOrigin :
    CriticalOriginStatement.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q} := by
  intro glob row packet P E pres restricted
  obtain ⟨ha, hf, tests, comp⟩ := glob E.L E.setting E.simple E.places E.infinity
  obtain ⟨deg, reads, _, _, cases⟩ := restricted ha hf ((tests E.seed).2 E.rules E.arch)
  obtain ⟨_, _, _, C₀, t₀, tag, mem, collapse⟩ :=
    row P pres E.L E.row E.A E.regime E.pattern E.plus E.reflects
  let y : Signs.X E.A E.regime := ⟨E.A.project t₀, mem⟩
  refine ⟨deg, ⟨y, ⟨C₀, t₀, tag, collapse, rfl⟩, ?_⟩, cases⟩
  obtain ⟨α, ha', _⟩ := (comp E.A E.residual E.localSigns E.residual).1
  have read₀ (C) (htags : E.Tags C) (d : (P.B.P P.x).family.Class) :
      (P.B.P P.x).family.collapse (P.p.component P.z) d = t₀.val (C.tag d) := by
    have same := E.row.block.injective ((tag d.out).trans (htags d.out).symm)
    change C₀.tag (Quotient.mk _ d.out) = C.tag (Quotient.mk _ d.out) at same
    rw [Quotient.out_eq] at same
    rw [← same, collapse]
  constructor
  · rintro z ⟨C, t, tags, ht, hz⟩
    obtain ⟨mark, inj, orbit⟩ := packet E.localSigns C
    apply Subtype.ext
    change z.val = E.A.project t₀
    rw [← hz, ← α.injective.eq_iff, ha', ha', ← inj.eq_iff,
      ((orbit t).2 _ ht).1, ((orbit t₀).2 _ (read₀ C tags)).1]
  intro C tags z
  obtain ⟨t, ht⟩ := E.A.onto z.val
  obtain ⟨hn, hs⟩ := reads z t ht
  have criterion : Signs.AtPacket E.localSigns C (E.localSigns.project t)
      (P.p.component P.z) ↔ z = y := by
    constructor
    · intro h
      apply Subtype.ext
      change z.val = E.A.project t₀
      rw [← ht, ← α.injective.eq_iff, ha', ha']
      exact ((h t₀ _ (read₀ C tags)).mpr rfl).symm
    · intro he a x' hx
      obtain ⟨mark, inj, orbit⟩ := packet E.localSigns C
      have h : E.A.project t = E.A.project t₀ := ht.trans (congrArg Subtype.val he)
      rw [← ha' t, h, ha', ← inj.eq_iff, ((orbit a).2 _ hx).1,
        ((orbit t₀).2 _ (read₀ C tags)).1]
  dsimp only
  rw [hn, hs]
  exact ⟨criterion, criterion⟩

end Langlands.Endoscopy.Tempered
