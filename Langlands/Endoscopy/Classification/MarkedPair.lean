import Langlands.Endoscopy.Classification.RepresentativeExchange

/-! # Ordered comparisons for a single GL pair -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {p : B.Presentation x}

namespace Presentation
variable (p)

/-- One inserted copy on each side, with the first copy on the negative side. -/
def splitPair (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (t : A (B.P p.residual).I) :
    A (B.P x).I := pad p.keep t + e (p.places (.inr (j,false)))

private theorem inserted_zero (t : A (B.P p.residual).I) (k) :
    pad p.keep t (p.places (.inr k)) = 0 := by
  change (∑ i, t i • e (p.places (.inl i))) (p.places (.inr k)) = 0
  simp [Finset.sum_apply,e]

/-- Representatives needing no exchange. -/
def OrientedPair (s : A (B.P x).I) : Prop := ∀ j, s (p.places (.inr (j,true))) = 0

theorem oriented_cases (one : p.t = 1) {s : A (B.P x).I} (hs : p.OrientedPair s) :
    s = pad p.keep (project p.keep s) ∨ ∃ j, s = p.splitPair j (project p.keep s) := by
  have keep (k) : s (p.places (.inl k)) = pad p.keep (project p.keep s) (p.places (.inl k)) :=
    (congrFun (project_pad p.keep (project p.keep s)) k).symm
  by_cases h : ∀ j, s (p.places (.inr (j,false))) = 0
  · left
    funext i
    obtain ⟨k,rfl⟩ := p.places.surjective i
    rcases k with k|⟨j,b⟩
    · exact keep k
    rw [inserted_zero]
    cases b
    · exact h j
    · exact hs j
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hj' : s (p.places (.inr (j,false))) = 1 :=
    ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _).resolve_left hj
  right
  refine ⟨j,?_⟩
  funext i
  obtain ⟨k,rfl⟩ := p.places.surjective i
  rcases k with k|⟨k,b⟩
  · simpa [splitPair,e] using keep k
  have hk : k = j := Subtype.ext (Fin.ext (by omega))
  subst k
  cases b <;> simp [splitPair,inserted_zero,e,hj',hs j]

theorem complement_oriented (one : p.t = 1) (s : A (B.P x).I) (hs : ¬ p.OrientedPair s) :
    p.OrientedPair (s + z _) := by
  obtain ⟨j,hj⟩ := not_forall.mp hs
  intro k
  have hk : k = j := Subtype.ext (Fin.ext (by omega))
  subst k
  have hj' : s (p.places (.inr (j,true))) = 1 :=
    ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _).resolve_left hj
  simp [z,hj',CharTwo.add_self_eq_zero]

/-- Both factors descend strictly for the split representative, regardless of
the image of this representative in the component quotient. -/
theorem splitPair_smaller (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (t : A (B.P p.residual).I) :
    let d := D.choice x (p.splitPair j t)
    d.pos.key.G.Smaller x.G ∧ d.neg.key.G.Smaller x.G := by
  let s := p.splitPair j t
  let d := D.choice x s
  have hp : (B.P x).block (p.places (.inr (j,true))) ∈ (B.P x).plus s := by
    refine Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ ?_))))
    simp [s,splitPair,inserted_zero,e]
  have hn : (B.P x).block (p.places (.inr (j,false))) ∈ (B.P x).minus s := by
    apply Multiset.mem_map_of_mem
    simp [s,splitPair,inserted_zero,e]
  have twist : Generic.TwistDimensions B.C := fun η h _ b => ⟨B.twist_dim η h b,B.twist_arthur η h b⟩
  have positive {M : Multiset B.C.Block} {b : B.C.Block} (hm : b ∈ M) : 0 < B.C.dimension M :=
    lt_of_lt_of_le (show 0 < B.C.dim b from Nat.mul_pos (B.C.lPos b) (B.C.arthurPos b))
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hm))
  have hpos : 0 < d.pos.key.G.degree := by
    rw [← B.degree d.pos.key, d.pos.eq, Generic.factor_dimension twist]
    exact positive hp
  have hneg : 0 < d.neg.key.G.degree := by
    rw [← B.degree d.neg.key, d.neg.eq, Generic.factor_dimension twist]
    exact positive hn
  have deg : d.pos.key.G.degree + d.neg.key.G.degree = x.G.degree := ((localFactors B).2.2 D x s).1
  change d.pos.key.G.degree < x.G.degree ∧ d.neg.key.G.degree < x.G.degree
  omega

end Presentation

namespace Transfers

/-- A single evaluating pair per overlap test for a proposed packet. -/
def PairAt (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)) (s : A (B.P x).I) : Prop :=
  ∀ f, D.OverlapTest x s f → ∃ h, (D.E x s).Matches f h ∧
    (D.E x s).value h = B.S.distribution (B.P x) Q s f

theorem pairAt_of_one (one : p.t = 1)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (hd : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0)
    (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y)
    (geo : ∀ s, p.OrientedPair s → ∃ Y : D.OrderedCuts x s, Geometry Y ∧ Y.KernelRows)
    (ex : ∀ s, ¬ p.OrientedPair s → D.Exchanges x s (s + z _))
    (padded : ∀ t, D.PairAt x Q (pad p.keep t))
    (split : ∀ j t, let d := D.choice x (p.splitPair j t)
      d.pos.key.G.Smaller x.G → d.neg.key.G.Smaller x.G → D.PairAt x Q (p.splitPair j t)) :
    ∀ s, D.PairAt x Q s := by
  have norm (s) (hs : p.OrientedPair s) : D.PairAt x Q s := by
    rcases p.oriented_cases one hs with he|⟨j,he⟩
    · exact he.symm ▸ padded (project p.keep s)
    obtain ⟨hp,hn⟩ := p.splitPair_smaller D j (project p.keep s)
    exact he.symm ▸ split j (project p.keep s) hp hn
  intro s
  by_cases hs : p.OrientedPair s
  · exact norm s hs
  have hc := p.complement_oriented one s hs
  obtain ⟨Y,G,H⟩ := geo _ hc
  exact (ex s hs).compare (by rw [map_add,GoodFamily.central_zero,add_zero]) hd first G H Q (norm _ hc)

end Transfers
end Langlands.Endoscopy.Classification.PacketTable
