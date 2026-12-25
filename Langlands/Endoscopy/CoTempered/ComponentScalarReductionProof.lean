import Langlands.Endoscopy.CoTempered.ComponentScalarReduction
import Langlands.Endoscopy.Classification.ActsOfALIRProof
import Langlands.Endoscopy.CoTempered.AubertRestrictionProof
import Langlands.Endoscopy.CoTempered.AubertPairsProof
import Langlands.Endoscopy.CoTempered.StarSummandProof
import Langlands.Endoscopy.CoTempered.LocalHalvingProof
import Langlands.Endoscopy.CoTempered.LocalTowerProof

/-! # The scalar calculation on the local system -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators

universe u v w i g r o a l h f t k n m

namespace ScalarCalculation

/-- Equality of constituent labels determines both entries of the marked occurrence. -/
private theorem counted {M G A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {L : PairedPacket M A} {P : PairedPacket G C} (N : InductionData L P)
    (hm : P.MultiplicityFree) : N.MultiplicityFree ∧ N.Disjoint := by
  have eq : ∀ j k : N.Occ, N.label (L.label j.1) j.2 = N.label (L.label k.1) k.2 → j = k := by
    intro j k e
    exact N.matchOcc.injective (hm ((N.preserves j).trans (e.trans (N.preserves k).symm)))
  constructor
  · rintro x ⟨d, rfl⟩ b b' e
    exact eq_of_heq (Sigma.mk.inj (eq ⟨d,b⟩ ⟨d,b'⟩ e)).2
  · rintro x ⟨d, rfl⟩ y ⟨d', rfl⟩ ne b b' e
    exact ne (congrArg L.label (Sigma.mk.inj (eq ⟨d,b⟩ ⟨d',b'⟩ e)).1)

private theorem transport_injective {α : Type*} (M : α → Type*) {x y : α} (h : x = y) :
    Function.Injective (fun z : M x => (h ▸ z : M y)) := by
  cases h
  exact Function.injective_id

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K} {F : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow F x) (J : B.Duality)

private theorem free (ht : B.ComponentTemperedSubset x) : (B.packet x).MultiplicityFree :=
  fun _ _ e => ht.2.1.1 (Subtype.ext e)

private theorem dualFree (ha : X.Assigned J) (ht : B.ComponentTemperedSubset X.swap.original) :
    (B.packet x).MultiplicityFree := by
  obtain ⟨e, he, _⟩ := ha
  intro b b' hb
  obtain ⟨j, rfl⟩ := e.surjective b
  obtain ⟨j', rfl⟩ := e.surjective b'
  rw [he, he] at hb
  have h := J.injective _ (show J.dual _ (X.swap.old.label j) = J.dual _ (X.swap.old.label j') from hb)
  apply congrArg e
  apply free ht
  exact transport_injective B.S.Irr (B.unique ((B.group_eq X.swap.original).trans
    (B.group_eq x).symm)) h

private theorem paired (hp : B.Presents x) : B.Paired x := by
  refine ⟨hp, fun j s => sq_eq_one_iff.mp ?_⟩
  unfold PacketTable.sign
  have hs : s + s = 0 := by
    funext j
    exact CharTwo.add_self_eq_zero (s j)
  rw [sq, ← AddChar.map_add_eq_mul, ← map_add, hs, map_zero, AddChar.map_zero_eq_one]

/-- Recover the tempered action for the particular splitting compared with the dual one. -/
private theorem compare (R : D.Operators) (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N) (s : B.Swap x) (ht : B.ComponentTemperedSubset s.original)
    (hpair : B.Paired s.original) (hb : B.PairingBijection s.original)
    (he : D.ECR2 s.original) (ha : R.ALIR s.original) (hi : B.Independent s.original)
    (hmodels : PairedInductions.{u,v,w,i,g,r,o,a,h,f} R p N S s) :
    ∀ (c : p.Class) (b b' : N.Summand c.val), b ≠ b' →
      AubertPair.{g,r,h,u,v,w,i,o,a} R p N S c b b' := by
  intro c b b' hne
  obtain ⟨P, hP, hP', e, q, d, Q, ⟨one, ⟨H, gH, fH, word, act⟩,
    Nt, St, indices, hr, hd, hQ⟩, hM⟩ := hmodels c b b' hne
  have hm := counted Nt (free ht)
  have hact := actsOfALIR R q Nt hr hm.1 hm.2 hpair hi he ha (finiteActionOrder R q word act)
  exact ⟨P, hP, hP', s, e, q, d, Q,
    ⟨one, hpair, hb.1, Nt, St, indices, hr, hact, hd, hQ⟩, hM⟩

variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

private theorem atTempered (hp : L.PacketInput G)
    (H : Index (Quadratic W)) (hH : H = G ∨ H.degree < G.degree)
    (φ : H.Param) (ht : H.Tempered φ) : L.Relations H φ := by
  rcases hH with rfl | lt
  · exact hp.1 φ ht
  · exact hp.2 H lt φ

/-- At one maximal stage, the marked diagram fixes one sign and the comparison
with the tempered parameter determines the others. -/
private theorem reflection
    (restriction : AubertRestrictionStatement.{u,v,w,i,g,r,o,a,l})
    (pairs : AubertPairsStatement.{g,r,h,u,v,w,i,o,a})
    (star : StarSummandStatement.{t,g,r,i,o,u,v,w,a})
    (half : LocalHalvingStatement.{u,v,w,i,g,r,o,a})
    (hp : L.PacketInput G) (ht : L.ComponentTemperedInput G)
    (hb : ∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ))
    (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} (L.table K) G.degree)
    (ha : U.Assigned) {y : Key K} (q : (L.table K).Presentation y) (N : q.Counts)
    (S : (L.ops K).Splitting q N) (hq : q.t = 1) (hn : (L.ops K).Realizes q N)
    (inputs : DiagramStages.{u,v,w,i,g,r,o,a,l,h,f,t} (L.ops K) G U q N S) :
    ∀ j, (L.ops K).OnSummand q N S q.flipAll j := by
  obtain ⟨H, he, φ⟩ := y
  subst K
  obtain ⟨hrange, hdeg, c, hi, hm, hs⟩ := inputs
  let X := U.source (H.key φ) hdeg c
  have hold := (ht H hdeg X.swap.φ X.swap.tempered).2
  have hbij := hb H hdeg X.swap.φ X.swap.tempered
  have rel := atTempered L G hp H hrange X.swap.φ X.swap.tempered
  have hfree := dualFree X U.J (ha _ _ _) hold
  have hinj := (restriction.2 L H φ X U.J (ha _ _ _)).1 hbij.1
  have hcomp := pairs.2 (L.ops H.extension) q N S hq
    (compare _ q N S X.swap hold rel.1.1 hbij rel.1.2.2 rel.2 hi hm)
  have hdist := ((star (L.ops H.extension) q).2 N S hfree).2 hs
  exact (half _ q N S hfree).2 hq (paired (L.presents _ _)) hinj hn hcomp hdist

end ScalarCalculation

open ScalarCalculation

/-- Combine the packet, comparison, diagram, halving and tower reductions
on the same local system. -/
theorem componentScalarReductionOf
    (restriction : AubertRestrictionStatement.{u,v,w,i,g,r,o,a,l})
    (pairs : AubertPairsStatement.{g,r,h,u,v,w,i,o,a})
    (star : StarSummandStatement.{t,g,r,i,o,u,v,w,a})
    (half : LocalHalvingStatement.{u,v,w,i,g,r,o,a})
    (tower : LocalTowerStatement.{u,v,w,i,g,r,o,a,k,n,m}) :
    ComponentScalarReductionStatement.{u,v,w,i,g,r,o,a,l,h,f,t,k,n,m} := by
  intro W _ _ L G ψ c B R x U hp ht hb ha compat hm
  let X := U.source x le_rfl c
  have hfree := dualFree X U.J (ha _ _ _) (ht G le_rfl X.swap.φ X.swap.tempered).2
  exact (tower R).2 (DiagramStages.{u,v,w,i,g,r,o,a,l,h,f,t} R G U)
    (reflection L G restriction pairs star half hp ht hb U ha) x hfree compat hm

/-- The scalar relation for the given co-tempered packet and normalized operators. -/
theorem componentScalarReduction : ComponentScalarReductionStatement.{u,v,w,i,g,r,o,a,l,h,f,t,k,n,m} :=
  componentScalarReductionOf aubertRestriction aubertPairs starSummand localHalving localTower

end Langlands.Endoscopy.CoTempered
