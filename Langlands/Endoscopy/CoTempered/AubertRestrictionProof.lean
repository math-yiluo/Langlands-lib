import Langlands.Endoscopy.CoTempered.AubertRestriction

/-! # Restricting the Aubert pairing and transporting tempered summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a l

namespace AubertRestriction

/-- Doubling a multiset leaves the weights on all old blocks unchanged. -/
private theorem weight_double {α : Type*} (D : α → α) (T U M : Multiset α)
    (hm : ∀ c ∈ M, c ∈ T) : overlapWeight D (T + (U + U)) M = overlapWeight D T M := by
  have mem (c : α) (hc : c ∈ T) :
      c ∈ evenFixed D (T + (U + U)) ↔ c ∈ evenFixed D T := by
    simp only [evenFixed, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add,
      hc, true_or, true_and, Multiset.count_add]
    have : (T.count c + (U.count c + U.count c)) % 2 = T.count c % 2 := by omega
    rw [this]
  symm
  apply Finset.sum_subset
  · exact fun c hc => (mem c (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc).1)).2 hc
  · intro c hc hn
    have h : c ∉ M := fun h' => hn ((mem c (hm c h')).1 hc)
    rw [Multiset.count_eq_zero.mpr h, Nat.cast_zero]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality)

theorem overlap_pad (p : B.Presentation x) (Y : B.AubertRow F p.residual)
    (s : A (B.P p.residual).I) : overlapSign X (BlockProjection.pad p.keep s) =
      overlapSign Y s := by
  let U := ∑ j : {j // B.C.goodType (B.P x).group (p.gl j)}, F.classes (p.gl j.val)
  have total : (∑ k, (X.weights k).classes) = (∑ j, (Y.weights j).classes) + (U + U) := by
    rw [← p.places.sum_comp (fun k => (X.weights k).classes), Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← X.good, p.keeps, p.inserts, ← Y.good, Finset.sum_add_distrib]
    rfl
  have keep (j) : (X.weights (p.keep j)).classes = (Y.weights j).classes := by
    rw [← X.good, ← Y.good]
    exact congrArg F.classes (p.keeps j)
  change parityCharacter (overlapParity F.dual (fun k => (X.weights k).classes)
    (∑ j, s j • e (p.keep j))) = parityCharacter (∑ j, s j *
      overlapWeight F.dual (∑ k, (Y.weights k).classes) (Y.weights j).classes)
  apply congrArg parityCharacter
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, overlapParity_e, smul_eq_mul, keep, total]
  exact congrArg (s j * ·) (weight_double _ _ _ _ (fun c hc =>
    Multiset.mem_sum.mpr ⟨j, Finset.mem_univ _, hc⟩))

private theorem pairing_injective {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) (h : Function.Injective (B.packet X.swap.original).pairing) :
    Function.Injective (B.packet x).pairing := by
  intro m n hmn
  obtain ⟨j, rfl⟩ := e.surjective m
  obtain ⟨k, rfl⟩ := e.surjective n
  have eq : (X.packet J).pairing j = (X.packet J).pairing k := by
    apply AddChar.ext
    intro s
    rw [← he.2, ← he.2, hmn]
  apply congrArg e
  apply h
  apply AddChar.compAddMonoidHom_injective_left X.swap.quotient.toAddMonoidHom
    X.swap.quotient.surjective
  exact mul_left_cancel eq

private theorem label_injective {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) (h : B.TemperedSubset X.swap.original) :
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

private theorem compatible {e : X.swap.old.Occ ≃ (B.packet x).Occ}
    (he : AssignedBy X J e) {R : D.Operators} (hc : R.Compatible X.swap.original)
    (hd : DualInduction X J R) : R.Compatible x := by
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

end AubertRestriction

open AubertRestriction in
/-- The correction restricts to the residual packet. With assigned Aubert duals,
separation of characters and compatible induction pass from the tempered row. -/
theorem aubertRestriction : AubertRestrictionStatement.{u,v,w,i,g,r,o,a,l} := by
  refine ⟨fun X p Y s => overlap_pad X p Y s, ?_⟩
  intro W _ _ L G ψ B R x F X J h
  obtain ⟨e, he⟩ : ∃ e, AssignedBy X J e := h
  refine ⟨pairing_injective X J he, ?_⟩
  intro hp hd
  exact compatible X J he (hp.1 X.swap.φ X.swap.tempered).2.1 hd

end Langlands.Endoscopy.CoTempered
