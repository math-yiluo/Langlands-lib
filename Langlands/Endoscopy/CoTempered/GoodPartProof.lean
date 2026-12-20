import Langlands.Endoscopy.CoTempered.GoodPart
import Langlands.Endoscopy.Packet.CharacterExtension
import Langlands.Endoscopy.Packet.ComponentInclusion

/-! # Transport of occurrences after deleting pairs of other types -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Packet.BlockProjection
open scoped Classical

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

private theorem select_good {C : ECR.Catalog.{u,v,w}} (P : ECR.Parameter.{u,v,w,i} C)
    (p : C.Block → Prop) [DecidablePred p] (hp : ∀ b, p b ↔ C.goodType P.group b) :
    P.blocks.filter p = Finset.univ.val.map P.block := by
  have h₁ : P.bad.filter p = 0 := by
    exact Multiset.filter_eq_nil.mpr fun b hb h => (P.other b hb).1 ((hp b).mp h)
  have h₂ : (P.bad.map C.dualConj).filter p = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro b hb h
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact (P.other a ha).2 ((hp _).mp h)
  have h₃ : (Finset.univ.val.map P.block).filter p = Finset.univ.val.map P.block := by
    apply Multiset.filter_eq_self.mpr
    intro b hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (hp _).mpr (P.good j)
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.filter_add, h₁, h₂, h₃,
    zero_add, add_zero]

theorem DeletesBad.degree (h : DeletesBad B x y) : y.G.degree ≤ x.G.degree := by
  obtain ⟨R,hR,_⟩ := h.remove
  rw [← B.degree x, ← B.degree y, hR, ECR.Catalog.dimension, ECR.Catalog.dimension,
    Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

theorem DeletesBad.good (h : DeletesBad B x y) :
    Finset.univ.val.map (B.P x).block = Finset.univ.val.map (B.P y).block := by
  obtain ⟨R,hR,hb⟩ := h.remove
  let p := B.C.goodType (B.P x).group
  have h₀ : R.filter p = 0 := Multiset.filter_eq_nil.mpr hb
  rw [← select_good (B.P x) p (fun _ => Iff.rfl), ← select_good (B.P y) p h.parity,
    hR, Multiset.filter_add, h₀, add_zero]

private theorem card_fiber {ι α : Type*} [Fintype ι] [DecidableEq α] (f : ι → α) (b : α) :
    Fintype.card {j // f j = b} = (Finset.univ.val.map f).count b := by
  rw [Fintype.card_subtype, Multiset.count_map]
  simp only [eq_comm (a := b)]
  rfl

theorem DeletesBad.reindex (h : DeletesBad B x y) :
    ∃ f : (B.P y).I ≃ (B.P x).I, ∀ k, (B.P x).block (f k) = (B.P y).block k := by
  let F (b : B.C.Block) : {k // (B.P y).block k = b} ≃ {j // (B.P x).block j = b} :=
    Fintype.equivOfCardEq ((card_fiber (B.P y).block b).trans
      ((congrArg (Multiset.count b) h.good.symm).trans (card_fiber (B.P x).block b).symm))
  exact ⟨Equiv.ofFiberEquiv F, Equiv.ofFiberEquiv_map F⟩

theorem DeletesBad.components (h : DeletesBad B x y) :
    ∃ f : (B.P y).family.Full ≃+ (B.P x).family.Full,
      ∀ j k, (B.P x).block j = (B.P y).block k →
        f ((B.P y).family.gen k) = (B.P x).family.gen j := by
  obtain ⟨t,ht⟩ := h.reindex
  have inc : BlockInclusion t.toEmbedding (B.P x).family (B.P y).family := by
    apply BlockInclusion.of_full
    · intro j k
      change (B.P x).block (t j) = (B.P x).block (t k) ↔
        (B.P y).block j = (B.P y).block k
      rw [ht, ht]
    · ext j
      exact iff_of_true (Finset.mem_map.mpr ⟨t.symm j, Finset.mem_univ _, t.apply_symm_apply j⟩)
        (Finset.mem_univ _)
  have surj : Function.Surjective inc.inclusion := by
    intro z
    obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective z
    have inj : Function.Injective (project t.toEmbedding) := by
      intro a b hab
      funext j
      obtain ⟨k,rfl⟩ := t.surjective j
      exact congrFun hab k
    refine ⟨(B.P y).family.centralRelations.mkQ (project t.toEmbedding s), ?_⟩
    rw [inc.inclusion_mkQ, inj (project_pad _ _)]
  refine ⟨AddEquiv.ofBijective inc.inclusion.toAddMonoidHom ⟨inc.injective, surj⟩, ?_⟩
  intro j k hjk
  exact (inc.inclusion_gen k).trans ((B.P x).family.gen_eq ((ht k).trans hjk.symm))

theorem DeletesBad.transport (h : DeletesBad B x y) (hy : B.PairingBijection y)
    (d : (B.packet x).Occ) : ∃! c, SamePairing B x y d c := by
  obtain ⟨f,hf⟩ := h.components
  obtain ⟨c,hc⟩ := hy.surjective (((B.packet x).pairing d).compAddMonoidHom f.toAddMonoidHom)
  have hs : SamePairing B x y d c := by
    intro j k hjk
    unfold PacketTable.sign
    rw [hc]
    exact congrArg ((B.packet x).pairing d) (hf j k hjk).symm
  refine ⟨c,hs,?_⟩
  intro c' hc'
  apply hy.injective
  apply (B.P y).family.addChar_ext
  obtain ⟨t,ht⟩ := h.reindex
  exact fun k => (hc' (t k) k (ht k)).symm.trans (hs (t k) k (ht k))

variable {p : B.Presentation x} {q : B.Presentation y}

theorem GoodPart.pure (h : GoodPart p q) : (B.P q.residual).bad = 0 := by
  by_contra hn
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hn
  have hm : b ∈ (B.P q.residual).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
  rw [h.part] at hm
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hm
  exact ((B.P q.residual).other _ hb).1 ((h.inducing _).mp ((B.P p.residual).good j))

theorem GoodPart.deletions (h : GoodPart p q) :
    DeletesBad B p.residual q.residual ∧ DeletesBad B x y := by
  let R := (B.P p.residual).bad + (B.P p.residual).bad.map B.C.dualConj
  have hR : (B.P p.residual).blocks = (B.P q.residual).blocks + R := by
    rw [h.part]
    unfold ECR.Parameter.blocks ECR.Catalog.expand R
    ac_rfl
  have hbad : ∀ b ∈ R, ¬ B.C.goodType (B.P p.residual).group b := by
    intro b hb
    rcases Multiset.mem_add.mp hb with h₁ | h₂
    · exact ((B.P p.residual).other _ h₁).1
    · obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h₂
      exact ((B.P p.residual).other _ ha).2
  refine ⟨⟨h.inducing,R,hR,hbad⟩,h.ambient,R,?_,fun b hb hg =>
    hbad b hb ((h.compatible b).mp hg)⟩
  have same : ∀ {m n : ℕ} (f : Fin m → B.C.Block) (g : Fin n → B.C.Block),
      m = n → (∀ j k, f j = g k) → Finset.univ.val.map f = Finset.univ.val.map g := by
    rintro m _ f g rfl he
    rw [show f = g from funext fun j => he j j]
  rw [p.blocks, q.blocks, hR, same p.gl q.gl (h.one.trans h.one'.symm) h.block,
    same (B.C.dualConj ∘ p.gl) (B.C.dualConj ∘ q.gl) (h.one.trans h.one'.symm)
      (fun j k => congrArg B.C.dualConj (h.block j k))]
  ac_rfl

theorem SamePairing.restrict {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators}
    {N : p.Counts} {M : q.Counts} (hp : R.Realizes p N) (hq : R.Realizes q M)
    {j : N.Occ} {k : M.Occ} (h : SamePairing B x y (N.matchOcc j) (M.matchOcc k)) :
    SamePairing B p.residual q.residual j.1 k.1 := by
  intro s t hst
  rw [← hp.2, ← hq.2, pad_e, pad_e]
  exact h _ _ ((p.keeps s).trans (hst.trans (q.keeps t).symm))

theorem goodPart : GoodPartStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B
  constructor
  · intro x y h
    exact ⟨h.degree,h.components,h.transport⟩
  intro x y p q h
  obtain ⟨h₀,h₁⟩ := h.deletions
  refine ⟨h.pure,h₀,h₁,?_⟩
  intro D R N M hp hq hy j
  obtain ⟨c,hc,uniq⟩ := h₁.transport hy (N.matchOcc j)
  obtain ⟨k,rfl⟩ := M.matchOcc.surjective c
  exact ⟨k,⟨hc, hc.restrict hp hq⟩,fun k' hk => M.matchOcc.injective (uniq _ hk.1)⟩

end Langlands.Endoscopy.CoTempered
