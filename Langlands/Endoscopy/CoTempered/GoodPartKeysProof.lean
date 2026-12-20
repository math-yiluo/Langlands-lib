import Langlands.Endoscopy.CoTempered.GoodPartKeys
import Langlands.Endoscopy.CoTempered.GoodPartProof

/-! # Constructing the smaller keys and the retained GL presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y u₀ : Key K}

private theorem smaller_index (G : Index (Quadratic W)) (n m : ℕ)
    (h : G.degree = n + 2 * m)
    (he : ∀ r η hr, G = .evenO r η hr → n = 0 → η = none) :
    ∃ H, RankChange G H ∧ H.degree = n := by
  suffices ∃ H, G.SameFamily H ∧ H.degree = n by
    obtain ⟨H,hs,hn⟩ := this
    exact ⟨H,⟨hs,m,hn.symm ▸ h⟩,hn⟩
  cases G with
  | oddSO r =>
    refine ⟨.oddSO (r-m), trivial, ?_⟩
    simp only [Index.degree] at h ⊢
    omega
  | sp r =>
    refine ⟨.sp (r-m), trivial, ?_⟩
    simp only [Index.degree] at h ⊢
    omega
  | evenO r η hr =>
    have h' : 2 * r = n + 2 * m := h
    refine ⟨.evenO (r-m) η (fun hz => he r η hr rfl (by omega)), rfl, ?_⟩
    simp only [Index.degree]
    omega
  | unitary E _ => exact ⟨.unitary E n,rfl,rfl⟩

theorem blocks_eq_zero_of_dimension_eq_zero (L : Multiset B.C.Block) (h : B.C.dimension L = 0) :
    L = 0 := by
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons b L _ =>
    have hb : 0 < B.C.dim b := Nat.mul_pos (B.C.lPos b) (B.C.arthurPos b)
    simp only [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at h
    omega

private theorem realize_subsum (H : StandardRange B) (x : Key K)
    (L J R : Multiset B.C.Block) (hg : ∀ b ∈ L, B.C.goodType (B.P x).group b)
    (hr : ∀ b ∈ R, ¬ B.C.goodType (B.P x).group b ∧
      ¬ B.C.goodType (B.P x).group (B.C.dualConj b))
    (hs : (B.P x).blocks = L + J + J.map B.C.dualConj + R + R.map B.C.dualConj) :
    ∃ y : Key K, RankChange x.G y.G ∧ (B.P y).blocks = L + J + J.map B.C.dualConj ∧
      DeletesBad B x y := by
  let A := L + J + J.map B.C.dualConj
  have hd : x.G.degree = B.C.dimension A + 2 * B.C.dimension R := by
    have hdual : B.C.dim ∘ B.C.dualConj = B.C.dim := funext H.dualDim
    rw [← B.degree, hs, two_mul]
    simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, hdual, add_assoc, A]
  have hdet (hk : K = none) : B.C.det A = B.C.det (B.P x).blocks := by
    rw [hs, H.pairDet hk A R]
  obtain ⟨G,hG,hdim⟩ := smaller_index x.G _ _ hd (by
    intro r η hr he hz
    have hk : K = none := by rw [← x.field_eq,he]; rfl
    apply H.discriminant x r η hr he
    rw [← hdet hk, blocks_eq_zero_of_dimension_eq_zero (B := B) A hz, H.emptyDet hk])
  obtain ⟨y,hy,hm⟩ := H.range x G hG L J hg hdim.symm hdet
  rw [← hy] at hG
  refine ⟨y,hG,hm,H.sign _ _ hG,R + R.map B.C.dualConj,?_,?_⟩
  · rw [hs, hm, add_assoc]
  · intro b hb
    rcases Multiset.mem_add.mp hb with h₁ | h₂
    · exact (hr b h₁).1
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h₂
    exact (hr a ha).2

private theorem family_square {G H L M : Index (Quadratic W)}
    (hg : G.SameFamily H) (hl : G.SameFamily L) (hm : H.SameFamily M) :
    L.SameFamily M := by
  cases G <;> cases H <;> simp only [Index.SameFamily] at hg
  all_goals
    cases L <;> simp only [Index.SameFamily] at hl
  all_goals
    cases M <;> simp only [Index.SameFamily] at hm ⊢
  all_goals exact hl.symm.trans (hg.trans hm)

private theorem single_map {α : Type*} {n : ℕ} (h : n = 1) (f : Fin n → α) (j : Fin n) :
    Finset.univ.val.map f = {f j} := by
  subst n
  rw [show (Finset.univ : Finset (Fin 1)) = {j} from
    Finset.ext fun i => iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr
      (Subsingleton.elim _ _))]
  simp

private theorem split_plane {G H : Index (Quadratic W)} (hs : G.SameFamily H)
    (hh : H = Index.splitEven 0) (hg : G.degree = 2) : G = Index.splitEven 1 := by
  subst H
  cases G <;> simp [Index.splitEven, Index.SameFamily, Index.degree] at hs hg ⊢
  exact ⟨hg,hs⟩

private theorem retained (p : B.Presentation x) (hp : p.t = 1) (j : Fin p.t)
    (h₀ : DeletesBad B p.residual u₀) (h : DeletesBad B x y)
    (hc : ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P p.residual).group b)
    (hs : y.G.SameFamily u₀.G)
    (hu : (B.P u₀).blocks = Finset.univ.val.map (B.P p.residual).block)
    (hy : (B.P y).blocks = (B.P u₀).blocks + {p.gl j} + {B.C.dualConj (p.gl j)})
    (hb : u₀.G = Index.splitEven 0 → B.C.dim (p.gl j) ≠ 1) :
    ∃ q : B.Presentation y, q.residual = u₀ ∧ GoodPart p q := by
  obtain ⟨f,hf⟩ := h₀.reindex
  obtain ⟨g,hg⟩ := h.reindex
  let a : {k // B.C.goodType (B.P y).group (p.gl k)} ≃
      {k // B.C.goodType (B.P x).group (p.gl k)} :=
    Equiv.subtypeEquivRight (fun k => (h.parity (p.gl k)).symm)
  have eq (k : Fin p.t) : k = j := Fin.ext (by have := k.isLt; have := j.isLt; omega)
  have bal : y.G.degree = u₀.G.degree + 2 * (List.ofFn (fun k => B.C.dim (p.gl k))).sum := by
    have hcst : (fun k => B.C.dim (p.gl k)) = fun _ : Fin p.t => B.C.dim (p.gl j) :=
      funext fun k => congrArg (B.C.dim ∘ p.gl) (eq k)
    rw [← B.degree y, ← B.degree u₀, hy, p.selfDual, hcst]
    simp [ECR.Catalog.dimension, hp, two_mul, add_assoc, add_left_comm]
  let q : B.Presentation y := {
    residual := u₀
    same := hs
    t := p.t
    gl := p.gl
    selfDual := p.selfDual
    balance := bal
    boundary := fun hzero hk => by rw [eq ⟨0,hk⟩]; exact hb hzero
    empty := fun hz => by omega
    blocks := by rw [hy, single_map hp p.gl j, single_map hp (B.C.dualConj ∘ p.gl) j]; rfl
    places := (Equiv.sumCongr f (Equiv.prodCongr a (Equiv.refl Bool))).trans
      (p.places.trans g.symm)
    keeps := by
      intro k
      let t := p.places (.inl (f k))
      exact (hg (g.symm t)).symm.trans ((congrArg (B.P x).block (g.apply_symm_apply t)).trans
        ((p.keeps _).trans (hf k)))
    inserts := by
      intro k b
      let t := p.places (.inr (a k,b))
      exact (hg (g.symm t)).symm.trans ((congrArg (B.P x).block (g.apply_symm_apply t)).trans
        (p.inserts (a k) b)) }
  exact ⟨q,rfl,hp,hp,fun s t => congrArg p.gl ((eq s).trans (eq t).symm),hu,hc,h.parity,
    h₀.parity⟩

theorem goodPartKeys : GoodPartKeysStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B H x p hp j
  let L := Finset.univ.val.map (B.P p.residual).block
  let R := (B.P p.residual).bad
  have hg : ∀ b ∈ L, B.C.goodType (B.P p.residual).group b := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (B.P p.residual).good k
  have hsum : (B.P p.residual).blocks = L + R + R.map B.C.dualConj := by
    unfold ECR.Parameter.blocks ECR.Catalog.expand L R
    ac_rfl
  obtain ⟨u₀,hr₀,hu,h₀⟩ := realize_subsum H p.residual L 0 R hg (B.P p.residual).other
    (by simpa using hsum)
  simp only [Multiset.map_zero, add_zero] at hu
  have hbad : (B.P u₀).bad = 0 := by
    by_contra ne
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero ne
    have hm : b ∈ (B.P u₀).blocks :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
    exact ((B.P u₀).other b hb).1 ((h₀.parity b).mp (hg b (hu ▸ hm)))
  have hc := H.sign x p.residual ⟨p.same,_,p.balance⟩
  obtain ⟨y,hr,hy,h⟩ := realize_subsum H x L {p.gl j} R
    (fun b hb => (hc b).mpr (hg b hb))
    (fun b hb => ⟨fun t => ((B.P p.residual).other b hb).1 ((hc _).mp t),
      fun t => ((B.P p.residual).other b hb).2 ((hc _).mp t)⟩)
    (by
      rw [p.blocks, hsum, single_map hp p.gl j, single_map hp (B.C.dualConj ∘ p.gl) j,
        Multiset.map_singleton, Function.comp_apply]
      ac_rfl)
  rw [Multiset.map_singleton, ← hu] at hy
  refine ⟨u₀,y,hr₀,hr,h₀.degree,h.degree,hu,hbad,hy,h₀,h,?_⟩
  have hs := family_square p.same hr.same hr₀.same
  by_cases hb : u₀.G = Index.splitEven 0 ∧ B.C.dim (p.gl j) = 1
  · have he : y.G.degree = 2 := by
      have hzero : B.C.dimension (B.P u₀).blocks = 0 := by rw [B.degree, hb.1]; rfl
      rw [← B.degree, hy, p.selfDual]
      simp [ECR.Catalog.dimension, hb.2] at hzero ⊢
      exact hzero
    have hone : B.C.lDim (p.gl j) = 1 ∧ B.C.arthurDim (p.gl j) = 1 := by
      simpa [ECR.Catalog.dim] using hb.2
    exact .inl ⟨hb.1,split_plane hs hb.1 he,hone⟩
  · exact .inr (retained p hp j h₀ h hc hs hu hy (fun hz hd => hb ⟨hz,hd⟩))

end Langlands.Endoscopy.CoTempered
