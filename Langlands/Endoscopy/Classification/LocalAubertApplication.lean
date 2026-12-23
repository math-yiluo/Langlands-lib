import Langlands.Endoscopy.Classification.LocalGeometricAubert
import Langlands.Endoscopy.Classification.LocalAubertExtension

/-! # The character stage on the extension of a tempered table -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Packet PacketTable.AubertFamily CoTempered
universe u v w i g r o a t l b m d
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- A single assignment for the entire co-tempered character stage at `G`.
The principal and ordered virtual tests use the actual point conventions. -/
def ConstructedCharacters (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} G.degree)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators) : Prop :=
  let E := L.extend F R
  let B := E.table G.extension
  let D := E.transfer G.extension
  let U := (F G.extension).installed
  ∀ (ψ : G.Param) (c : G.CoTempered ψ),
    let x := G.key ψ
    (U.source x le_rfl c).Prescribed U.J ∧
    E.row.Character G ψ ∧ E.PointCharacter G ψ ∧ (B.packet x).MultiplicityFree ∧
    (∃ T : Twisted D x, U.PointPrincipal D x le_rfl c T ∧ U.Normalized D x T) ∧
    (∃ cl : Closed (n := G.degree) D x, U.PointEndoscopic D x le_rfl c cl) ∧
    ∀ s f, B.S.Support (B.P x) s f → ∀ t t', (D.E x s).Matches f t →
      (D.E x s).Matches f t' → B.pointProduct (D.E x s) t = B.pointProduct (D.E x s) t'

variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W) (G : Index (Quadratic W))
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (P : StarPlace.{t,u} W)
    (H : ∀ (ψ : G.Param) (c : G.CoTempered ψ),
      GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} (L.extend F R) ψ c P)
    (same : ∀ ψ c, (H ψ c).U = (F G.extension).installed)
    (overlap : (F G.extension).Overlap)
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})
    (C : Comparisons W)

include same overlap pr ord

/-- The tempered hypothesis concerns the original system. All co-tempered
parameters of this index use the same extension of that system. -/
theorem construct_of_hypothesis511 (hh : (L.row.claims C).Hypothesis511 G) :
    L.ConstructedCharacters G F R := by
  have ht := (L.extend_hypothesis511 F R C G).mpr hh
  have ha := (F G.extension).assigned_iff.mpr overlap
  intro ψ c
  have e := same ψ c
  have assigned : (H ψ c).U.Assigned := e.symm ▸ ha
  obtain ⟨hp,hc,hpnt,hfree,hpr,hen⟩ := (H ψ c).of_hypothesis511 pr ord assigned C ht
  have hn := (H ψ c).Y.normalized (H ψ c).U (H ψ c).detects
  refine ⟨?_, hc, hpnt, hfree, ⟨(H ψ c).Y.cuts, ?_, ?_⟩, ?_, ?_⟩
  · rw [← e]
    exact hp
  · rw [← e]
    exact hpr
  · rw [← e]
    exact hn
  · rw [← e]
    exact hen
  · intro s f hf t t' hm hm'
    exact (hpnt.2.2 s f hf t hm).trans (hpnt.2.2 s f hf t' hm').symm

/-- The point supplement for the original packet induction hypothesis
is used before the extension, so it imposes no intertwining identities
on the newly adjoined packets. -/
theorem construct_of_hypothesis1104 (h0 : ∀ K, (L.table K).TrivialEndpoint)
    (hh : (L.row.claims C).Hypothesis1104 G) (supp : L.Supplement G) :
    L.ConstructedCharacters G F R := by
  have ranges := L.pointRanges h0 G
  have hp := (ranges.2.2.2 C).1.mp hh
  exact L.construct_of_hypothesis511 G F R P H same overlap pr ord C
    ((ranges.2.2.2 C).2.1.mpr ((ranges.2.2.1 hp).mpr supp))

/-- The simultaneous version needs the earlier stages only on the
original system. -/
theorem construct_of_early (hb : (L.row.claims C).Below G) (he : L.row.Early C G) :
    L.ConstructedCharacters G F R :=
  L.construct_of_hypothesis511 G F R P H same overlap pr ord C
    (((L.row.boundary C G).2.2 hb he).2.2.1)

end Langlands.Endoscopy.Classification.LocalSystem
