import Langlands.Endoscopy.CoTempered.ComponentSwapGeometry
import Langlands.Endoscopy.CoTempered.DualSplittingProof
import Langlands.Endoscopy.CoTempered.SummandPairProof
import Langlands.Endoscopy.CoTempered.AubertRestrictionProof
import Langlands.Endoscopy.Classification.LocalIndependenceProof

/-! # The tempered source of the dual splitting and the one-block comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
universe u v w i g r o a l h t

namespace ComponentRestriction
open scoped Classical
open AubertRestriction

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality)

private theorem label_injective {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) (h : B.ComponentTemperedSubset X.swap.original) :
    Function.Injective (B.packet x).label := by
  have old : Function.Injective (B.packet X.swap.original).label :=
    fun _ _ eq => h.2.1.1 (Subtype.ext eq)
  have tr {α β : B.C.G} (h : α = β) :
      Function.Injective (fun z : B.S.Irr α => (h ▸ z : B.S.Irr β)) := by
    subst β
    exact Function.injective_id
  intro m n hmn
  obtain ⟨j, rfl⟩ := e.surjective m
  obtain ⟨k, rfl⟩ := e.surjective n
  rw [he.1, he.1] at hmn
  apply congrArg e
  apply old
  have hOld : X.swap.old.label j = X.swap.old.label k := J.injective _ hmn
  exact tr (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)) hOld

private theorem sign_assigned {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) (j : X.swap.old.Occ) (s : A (B.P x).I) :
    B.sign x (e j) s = overlapSign X s * (B.packet X.swap.original).pairing j
      (X.swap.quotient ((B.P x).family.centralRelations.mkQ s)) := by
  rw [PacketTable.sign, he.2]
  rfl

private theorem pairing_cast {y z : Key K} (h : y = z) (d : (B.packet y).Occ)
    (s : (B.P y).family.Full) :
    (B.packet z).pairing (Equiv.cast (congrArg (fun a => (B.packet a).Occ) h) d)
        ((congrArg (fun a => (B.P a).family.Full) h) ▸ s) = (B.packet y).pairing d s := by
  subst z
  rfl

private theorem sign_restrict {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) (p : B.Presentation x) (Y : B.AubertRow F p.residual)
    (q : B.Presentation X.swap.original) (h : q.residual = Y.swap.original)
    (ha : Aligned X p Y q h) {e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ}
    (he₀ : AssignedBy Y J e₀) {R : D.Operators} {Nt : q.Counts} (ht : R.Realizes q Nt)
    (j : Nt.Occ) (s : A (B.P p.residual).I) :
    B.sign x (e (Nt.matchOcc j)) (BlockProjection.pad p.keep s) =
      B.sign p.residual (e₀ (residualEquiv X p Y q h j.1)) s := by
  obtain ⟨t, hx, hy⟩ := ha s
  refine (sign_assigned X J he (Nt.matchOcc j) _).trans
    (Eq.trans ?_ (sign_assigned Y J he₀ _ s).symm)
  rw [overlap_pad X p Y, hx, hy]
  apply congrArg (overlapSign Y s * ·)
  exact (ht.2 j t).trans (pairing_cast (B := B) h j.1 _).symm

/-- Relabel all the terms of a direct sum along an equivalence. -/
private theorem reindex {H : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ H.X V} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (l : κ → LocalGroup.Irr.{g,r} H)
    (h : Nonempty (Summands ρ (fun j => (H.model (l (e j))).representation))) :
    Nonempty (Summands ρ (fun k => (H.model (l k)).representation)) := by
  obtain ⟨S⟩ := h
  have eq : l = fun k => l (e (e.symm k)) := by ext k; rw [e.apply_symm_apply]
  rw [eq]
  exact ⟨{
    inc := fun k => S.inc (e.symm k)
    proj := fun k => S.proj (e.symm k)
    retract := fun k => S.retract (e.symm k)
    orthogonal := fun k m hk => S.orthogonal _ _ (e.symm.injective.ne hk)
    total := fun y => (e.symm.sum_comp (fun j => S.inc j (S.proj j y))).trans (S.total y) }⟩

/-- When the base labels separate indices, the fiber of the total list over a
label is precisely the list of summands at the corresponding index. -/
private theorem fiber_bijective {ι M : Type*} (l : ι → M) (hl : Function.Injective l)
    (T : ι → Type*) (d : ι) : Function.Bijective (fun b : T d =>
      (⟨⟨d, b⟩, rfl⟩ : {j : Sigma T // l j.1 = l d})) := by
  constructor
  · intro b c h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨d', b⟩, h⟩
    have : d' = d := hl h
    subst d'
    exact ⟨b, rfl⟩

/-- Group the marked occurrences by the actual inducing label. The input
splittings are indexed by occurrences, while the output uses the support. -/
private theorem realize_of_occurrences (R : D.Operators) (p : B.Presentation x)
    (hinj : Function.Injective (B.packet p.residual).label)
    {ι : Type o} (f : ι ≃ (B.packet p.residual).Occ) (T : ι → Type o)
    [∀ d, Fintype (T d)] (m : Sigma T ≃ (B.packet x).Occ)
    (hs : ∀ d, Nonempty (Summands (R.ind p ((B.packet p.residual).toSupport (f d)))
      (fun b : T d => ((B.group x).model ((B.packet x).label (m ⟨d,b⟩))).representation)))
    (hr : ∀ (j : Sigma T) s, B.sign x (m j) (BlockProjection.pad p.keep s) =
      B.sign p.residual (f j.1) s) : ∃ N, R.Realizes p N := by
  let L := B.packet p.residual
  let A := B.packet x
  let : Fintype ι := Fintype.ofEquiv _ f.symm
  let S := fun c => {j : Sigma T // L.label (f j.1) = c}
  let E (d : ι) : T d ≃ S (L.label (f d)) :=
    Equiv.ofBijective _ (fiber_bijective (L.label ∘ f) (hinj.comp f.injective) T d)
  let t : Sigma T ≃ Σ i : L.Occ, S (L.label i) := Equiv.sigmaCongr f E
  let N : p.Counts := {
    Summand := S
    label := fun _ b => A.label (m b.val)
    matchOcc := t.symm.trans m
    preserves := by
      intro k
      obtain ⟨j, rfl⟩ := t.surjective k
      rw [Equiv.trans_apply, t.symm_apply_apply]
      rfl }
  refine ⟨N, ⟨?_⟩, ?_⟩
  · intro c
    apply Classical.choice
    obtain ⟨i, hi⟩ := c.property
    obtain ⟨d, rfl⟩ := f.surjective i
    have hc : c = L.toSupport (f d) := Subtype.ext hi.symm
    subst c
    exact reindex (H := B.group x) (E d) (N.label (L.label (f d))) (hs d)
  · intro k s
    obtain ⟨j, rfl⟩ := t.surjective k
    change B.sign x (m (t.symm (t j))) _ = B.sign p.residual (f j.1) s
    rw [t.symm_apply_apply]
    exact hr j s

private def Induction (R : D.Operators) : Prop :=
  ∀ p : B.Presentation x, ∃ (Y : B.AubertRow F p.residual) (q : B.Presentation X.swap.original)
    (h : q.residual = Y.swap.original), q.t = p.t ∧ Aligned X p Y q h ∧
    Y.Assigned J ∧ B.ComponentTemperedSubset Y.swap.original ∧
      ∀ (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ), AssignedBy Y J e₀ →
        ∀ Nt : q.Counts, R.Realizes q Nt → DualSplits X J p Y q R h e₀ Nt

private theorem compatible {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) {R : D.Operators} (hc : R.Compatible X.swap.original)
    (hd : Induction X J R) : R.Compatible x := by
  intro p
  obtain ⟨Y, q, h, _, ha, hy, htemp, hs⟩ := hd p
  obtain ⟨e₀, he₀⟩ : ∃ e₀, AssignedBy Y J e₀ := hy
  obtain ⟨Nt, ht⟩ := hc q
  let f := (residualEquiv X p Y q h).trans e₀
  let T (d : (B.packet q.residual).Occ) := Nt.Summand ((B.packet q.residual).label d)
  let m : Sigma T ≃ (B.packet x).Occ := Nt.matchOcc.trans e
  refine realize_of_occurrences R p (label_injective Y J he₀ htemp) f T m ?_
    (sign_restrict X J he p Y q h ha he₀ ht)
  intro d
  have labels : (fun b : T d => (B.packet x).label (m ⟨d,b⟩)) =
      fun b => (X.packet J).label (Nt.matchOcc ⟨d,b⟩) :=
    funext fun b => he.1 (Nt.matchOcc ⟨d,b⟩)
  let splits (l : T d → B.S.Irr (B.P x).group) : Prop := Nonempty
    (Summands (R.ind p ((B.packet p.residual).toSupport (f d)))
      (fun b => ((B.group x).model (l b)).representation))
  exact (congrArg splits labels).mpr (hs e₀ he₀ Nt ht d)

end ComponentRestriction

namespace SwapGeometry
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {m : ℕ} {U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B m}
    {x : Key K} {hx : x.G.degree ≤ m} {c : x.G.CoTempered x.ψ} {p : B.Presentation x}

private theorem sourceSubset (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ht : L.ComponentTemperedInput G)
    {y : Key K} (hy : y.G.degree ≤ G.degree) (s : (L.table K).Swap y) :
    (L.table K).ComponentTemperedSubset s.original := by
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
    (ht : B.ComponentTemperedSubset X.swap.original) : (B.packet x).MultiplicityFree := by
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
theorem componentSwapGeometryOf (dual : DualSplittingStatement.{g,r,r,o,u,v,w,i,o,a,l})
    (pairs : SummandPairStatement.{u,v,w,i,g,r,o,a,h})
    (restriction : AubertRestrictionStatement.{u,v,w,i,g,r,o,a,l})
    (indep : LocalIndependenceStatement.{u,v,w,i,g,r,o}) :
    ComponentSwapGeometryStatement.{u,v,w,i,g,r,o,a,l,h,t} := by
  intro W _ _ L G hp ht hb K U ha x hx c range R
  obtain ⟨H, eq, ψ⟩ := x
  subst K
  let X := U.source (H.key ψ) hx c
  have hrel : L.Relations H X.swap.φ := by
    change H = G ∨ H.degree < G.degree at range
    rcases range with rfl | lt
    · exact hp.1 _ X.swap.tempered
    · exact hp.2 H lt _
  have hfree := dualFree X U.J (ha _ _ _) (ht H hx X.swap.φ X.swap.tempered).2
  refine ⟨hfree, ?_, ?_⟩
  · intro all
    obtain ⟨e, he⟩ : ∃ e, AssignedBy X U.J e := ha (H.key ψ) hx c
    refine ComponentRestriction.compatible X U.J he hrel.2.1 ?_
    intro p
    obtain ⟨Z⟩ := all p
    let Y := U.source p.residual ((residualBound p).trans hx) Z.co
    refine ⟨Y, Z.q, Z.same, Z.count, Z.aligned, ha _ _ _,
      sourceSubset L G ht ((residualBound p).trans hx) Y.swap, ?_⟩
    intro e₀ h₀ Nt hn
    obtain ⟨St⟩ := hn.1
    exact dual.2 X U.J p Y Z.q R Z.same e₀ Nt St (Z.images e₀ h₀ Nt hn St)
  · intro p N S one hr Z ref hs
    refine ⟨range, hx, c, indep.2 _ _, ?_, hs⟩
    have hi := (hb H hx X.swap.φ X.swap.tempered).1
    have hj := (restriction.2 L H ψ X U.J (ha _ _ _)).1 hi
    exact (pairs R p N S one (signPair (L.presents _ _)) hj hr).2.2 hfree X.swap
      hrel.1.1 hi (Z.compare dual ha one ref hrel.2.1)

/-- Assigned packets are multiplicity-free. Swapped presentations give
compatible splittings and the one-block diagram comparison. -/
theorem componentSwapGeometry : ComponentSwapGeometryStatement.{u,v,w,i,g,r,o,a,l,h,t} :=
  componentSwapGeometryOf dualSplitting summandPair aubertRestriction localIndependence

end Langlands.Endoscopy.CoTempered
