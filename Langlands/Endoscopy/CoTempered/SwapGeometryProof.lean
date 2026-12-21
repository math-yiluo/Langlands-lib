import Langlands.Endoscopy.CoTempered.SwapGeometry
import Langlands.Endoscopy.CoTempered.DualSplittingProof
import Langlands.Endoscopy.CoTempered.SummandPairProof
import Langlands.Endoscopy.CoTempered.AubertRestrictionProof
import Langlands.Endoscopy.Classification.LocalIndependenceProof

/-! # The tempered source of the dual splitting and the one-block comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
universe u v w i g r o a l h t

namespace SwapGeometry
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {m : ℕ} {U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B m}
    {x : Key K} {hx : x.G.degree ≤ m} {c : x.G.CoTempered x.ψ} {p : B.Presentation x}

private theorem sourceSubset (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ht : L.TemperedInput G)
    {y : Key K} (hy : y.G.degree ≤ G.degree) (s : (L.table K).Swap y) :
    (L.table K).TemperedSubset s.original := by
  obtain ⟨H, eq, ψ⟩ := y
  subst K
  exact (ht H hy s.φ s.tempered).2

private theorem signPair (hp : B.Presents x) : B.Paired x := by
  refine ⟨hp, fun j s => sq_eq_one_iff.mp ?_⟩
  unfold PacketTable.sign
  have hs : s + s = 0 := funext fun k => CharTwo.add_self_eq_zero (s k)
  rw [sq, ← AddChar.map_add_eq_mul, ← map_add, hs, map_zero, AddChar.map_zero_eq_one]

private theorem labelInjective {α : Type*} (M : α → Type*) {x y : α} (h : x = y) :
    Function.Injective (fun z : M x => (h ▸ z : M y)) := by
  cases h
  exact Function.injective_id

private theorem dualFree {F : InfinitesimalData.{u,v,w,l} B.C}
    (X : B.AubertRow F x) (J : B.Duality) (ha : X.Assigned J)
    (ht : B.TemperedSubset X.swap.original) : (B.packet x).MultiplicityFree := by
  obtain ⟨e, he, _⟩ := ha
  intro b b' hb
  obtain ⟨j, rfl⟩ := e.surjective b
  obtain ⟨j', rfl⟩ := e.surjective b'
  rw [he, he] at hb
  have h := J.injective _ (show J.dual _ (X.swap.old.label j) = J.dual _ (X.swap.old.label j') from hb)
  apply congrArg e
  apply ht.2.1.1
  exact Subtype.ext (labelInjective B.S.Irr (B.unique ((B.group_eq X.swap.original).trans
    (B.group_eq x).symm)) h)

private theorem onto (Z : SwapGeometry R U hx c p) (e₀) :
    Function.Surjective (Z.inducing e₀) := by
  rintro ⟨b, j, rfl⟩
  obtain ⟨k, rfl⟩ := e₀.surjective j
  obtain ⟨d, rfl⟩ := (residualEquiv (U.source x hx c) p
    (U.source p.residual ((residualBound p).trans hx) Z.co) Z.q Z.same).surjective k
  exact ⟨d, rfl⟩

private theorem bySource {A C : Type*} {f : A → C} (hf : Function.Surjective f)
    {P : C → Prop} (h : ∀ d, P (f d)) : ∀ z, P z := by
  intro z
  obtain ⟨d, rfl⟩ := hf z
  exact h d

set_option maxHeartbeats 1050000 in
private theorem compare (dual : DualSplittingStatement.{g,r,r,o,u,v,w,i,o,a,l})
    (ha : U.Assigned) (one : p.t = 1) (Z : SwapGeometry R U hx c p)
    (ref : SwapGeometry.Reflection.{u,v,w,i,g,r,o,a,l,h} Z)
    (compat : R.Compatible (U.source x hx c).swap.original) :
    InductionComparisons.{u,v,w,i,g,r,o,a,h} R p (U.source x hx c).swap := by
  let X := U.source x hx c
  let Y := U.source p.residual ((residualBound p).trans hx) Z.co
  let e₀ := (ha p.residual ((residualBound p).trans hx) Z.co).choose
  have h₀ : AssignedBy Y U.J e₀ := (ha p.residual ((residualBound p).trans hx) Z.co).choose_spec
  let Nt := (compat Z.q).choose
  have ht : R.Realizes Z.q Nt := (compat Z.q).choose_spec
  let St := Classical.choice ht.1
  have splits := dual.2 X U.J p Y Z.q R Z.same e₀ Nt St (Z.images e₀ h₀ Nt ht St)
  unfold InductionComparisons
  refine bySource (Z.onto e₀) ?_
  intro d
  have hm := ref.2 e₀ h₀ d
  refine ⟨hm.choose, Z.q, d, Nt, Z.count.trans one, ref.1, ht, ?_, hm.choose_spec⟩
  unfold inducing
  exact ⟨fun b => (X.packet U.J).label (Nt.matchOcc ⟨d, b⟩), splits d⟩

end SwapGeometry

open SwapGeometry

set_option maxHeartbeats 2300000 in
/-- Assemble the geometric reduction from splitting, matching, restriction and
independence of characters. -/
theorem swapGeometryOf (dual : DualSplittingStatement.{g,r,r,o,u,v,w,i,o,a,l})
    (pairs : SummandPairStatement.{u,v,w,i,g,r,o,a,h})
    (restriction : AubertRestrictionStatement.{u,v,w,i,g,r,o,a,l})
    (indep : LocalIndependenceStatement.{u,v,w,i,g,r,o}) :
    SwapGeometryStatement.{u,v,w,i,g,r,o,a,l,h,t} := by
  intro W _ _ L G hp ht hb K U ha x hx c range R X
  obtain ⟨H, eq, ψ⟩ := x
  subst K
  have hfree := dualFree X U.J (ha _ _ _) (ht H hx X.swap.φ X.swap.tempered).2
  refine ⟨hfree, ?_, ?_⟩
  · intro all p
    obtain ⟨Z⟩ := all p
    let Y := U.source p.residual ((residualBound p).trans hx) Z.co
    refine ⟨Y, Z.q, Z.same, Z.count, Z.aligned, ha _ _ _,
      sourceSubset L G ht ((residualBound p).trans hx) Y.swap, ?_⟩
    intro e₀ h₀ Nt hn
    obtain ⟨St⟩ := hn.1
    exact dual.2 X U.J p Y Z.q R Z.same e₀ Nt St (Z.images e₀ h₀ Nt hn St)
  · intro p N S one hr Z ref hs
    refine ⟨range, hx, c, indep.2 _ _, ?_, hs⟩
    have hrel : L.Relations H X.swap.φ := by
      change H = G ∨ H.degree < G.degree at range
      rcases range with rfl | lt
      · exact hp.1 _ X.swap.tempered
      · exact hp.2 H lt _
    have hi := (hb H hx X.swap.φ X.swap.tempered).1
    have hj := (restriction.2 L H ψ X U.J (ha _ _ _)).1 hi
    exact (pairs R p N S one (signPair (L.presents _ _)) hj hr).2.2 hfree X.swap
      hrel.1.1 hi (Z.compare dual ha one ref hrel.2.1)

/-- The assigned dual packet is multiplicity-free. The given geometric data
supply dual induction and the comparison for each specified one-block splitting. -/
theorem swapGeometry : SwapGeometryStatement.{u,v,w,i,g,r,o,a,l,h,t} :=
  swapGeometryOf dualSplitting summandPair aubertRestriction localIndependence

end Langlands.Endoscopy.CoTempered
