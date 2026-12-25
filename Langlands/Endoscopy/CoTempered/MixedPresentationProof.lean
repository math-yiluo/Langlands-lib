import Langlands.Endoscopy.CoTempered.MixedPresentation
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof

/-! # Constructing the auxiliary induction from the catalog range -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open scoped Classical
universe t v k i g r o
namespace MixedPresentation

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

private theorem select (H : StandardRange B) (x : Key K) (L J : Multiset B.C.Block)
    (m : ℕ) (hg : ∀ a ∈ L, B.C.goodType (B.P x).group a)
    (hd : x.G.degree = B.C.dimension (L + J + J.map B.C.dualConj) + 2 * m)
    (he : K = none → B.C.det (L + J + J.map B.C.dualConj) = B.C.det (B.P x).blocks) :
    ∃ y : Key K, RankChange x.G y.G ∧ (B.P y).blocks = L + J + J.map B.C.dualConj := by
  let A := L + J + J.map B.C.dualConj
  let n := B.C.dimension A
  have disc : ∀ r η hr, x.G = .evenO r η hr → n = 0 → η = none := by
    intro r η hr hrank hn
    have hk : K = none := by rw [← x.field_eq, hrank]; rfl
    apply H.discriminant x r η hr hrank
    rw [← he hk]
    change B.C.det A = 1
    rw [blocks_eq_zero_of_dimension_eq_zero (B := B) A hn, H.emptyDet hk]
  have index (G : Index (Quadratic V)) (h : G.degree = n + 2 * m)
      (h₀ : ∀ r η hr, G = .evenO r η hr → n = 0 → η = none) :
      ∃ G', G.SameFamily G' ∧ G'.degree = n := by
    cases G with
    | oddSO r =>
      refine ⟨.oddSO (r-m),trivial,?_⟩
      simp only [Index.degree] at h ⊢
      omega
    | sp r =>
      refine ⟨.sp (r-m),trivial,?_⟩
      simp only [Index.degree] at h ⊢
      omega
    | evenO r η hr =>
      simp only [Index.degree] at h
      refine ⟨.evenO (r-m) η (fun hz => h₀ r η hr rfl (by omega)),rfl,?_⟩
      simp only [Index.degree]
      omega
    | unitary E _ => exact ⟨.unitary E n,rfl,rfl⟩
  obtain ⟨G,hs,hn⟩ := index x.G hd disc
  have hr : RankChange x.G G := ⟨hs,m,by rw [hn]; exact hd⟩
  obtain ⟨y,rfl,h⟩ := H.range x G hr L J hg hn.symm he
  exact ⟨y,hr,h⟩

private theorem goodFilter (y : Key K) (P : B.C.Block → Prop) [DecidablePred P]
    (hp : ∀ a, P a ↔ B.C.goodType (B.P y).group a) :
    (B.P y).blocks.filter P = Finset.univ.val.map (B.P y).block := by
  have h₁ : (B.P y).bad.filter P = 0 :=
    Multiset.filter_eq_nil.mpr fun b hb h => ((B.P y).other b hb).1 ((hp b).mp h)
  have h₂ : ((B.P y).bad.map B.C.dualConj).filter P = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro b hb h
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact ((B.P y).other a ha).2 ((hp _).mp h)
  have h₃ : (Finset.univ.val.map (B.P y).block).filter P = Finset.univ.val.map (B.P y).block := by
    apply Multiset.filter_eq_self.mpr
    intro b hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (hp _).mpr ((B.P y).good j)
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.filter_add, h₁, h₂, h₃,
    zero_add, add_zero]

private theorem occurrenceSum {α β : Type*} [Fintype α] (f : α → β) :
    Finset.univ.val.map f = ∑ a, ({f a} : Multiset β) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map f),
    Multiset.map_map]
  rfl

private theorem placements (y u : Key K) (b : B.C.Block)
    (hp : ∀ a, B.C.goodType (B.P y).group a ↔ B.C.goodType (B.P u).group a)
    (hs : (B.P y).blocks = (B.P u).blocks + {b} + {b}) :
    ∃ f : (B.P u).I ⊕ ({_j : Fin 1 // B.C.goodType (B.P y).group b} × Bool) ≃ (B.P y).I,
      (∀ k, (B.P y).block (f (.inl k)) = (B.P u).block k) ∧
      ∀ j a, (B.P y).block (f (.inr (j,a))) = b := by
  let P := B.C.goodType (B.P y).group
  let v : (B.P u).I ⊕ ({_j : Fin 1 // P b} × Bool) → B.C.Block :=
    Sum.elim (B.P u).block (fun _ => b)
  have eq : Finset.univ.val.map v = Finset.univ.val.map (B.P y).block := by
    rw [← goodFilter (B := B) y P (fun _ => Iff.rfl), hs,
      Multiset.filter_add, Multiset.filter_add, goodFilter (B := B) u P hp,
      occurrenceSum v, Fintype.sum_sum_type, occurrenceSum (B.P u).block]
    by_cases hb : P b
    · simp [v, Fintype.card_subtype, Multiset.filter_singleton, hb, two_smul, add_assoc]
    · simp [v, Multiset.filter_singleton, hb]
  obtain ⟨f,hf⟩ := exists_equiv_of_map_univ_eq v (B.P y).block eq
  exact ⟨f,fun k => hf (.inl k),fun j a => hf (.inr (j,a))⟩

private theorem square {G H L M : Index (Quadratic V)} (hg : G.SameFamily H)
    (hl : G.SameFamily L) (hm : H.SameFamily M) : L.SameFamily M := by
  cases G <;> cases H <;> cases L <;> cases M <;> simp_all [Index.SameFamily]

private theorem single {α : Type*} {n : ℕ} (h : n = 1) (f : Fin n → α) (j : Fin n) :
    Finset.univ.val.map f = {f j} := by
  subst n
  rw [show (Finset.univ : Finset (Fin 1)) = {j} from
    Finset.ext fun i => iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr
      (Subsingleton.elim _ _))]
  simp

end MixedPresentation
open MixedPresentation

set_option maxHeartbeats 600000 in
theorem mixedPresentation : MixedPresentationStatement.{t,v,k,i,g,r,o} := by
  intro V _ _ K B H x p hp j L b m hg he hd hself hdim hb
  have hc := H.sign x p.residual ⟨p.same,_,p.balance⟩
  obtain ⟨u,hu,eu⟩ := select H p.residual L 0 m hg (by simpa using hd)
    (by simpa using he)
  simp only [Multiset.map_zero, add_zero] at eu
  have du : u.G.degree = B.C.dimension L := by rw [← B.degree u,eu]
  have bad : (B.P u).bad = 0 := by
    by_contra ne
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero ne
    have hm : a ∈ (B.P u).blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl ha)))
    exact ((B.P u).other a ha).1 ((H.sign _ _ hu a).mp (hg a (eu ▸ hm)))
  have blocks : (B.P x).blocks = (B.P p.residual).blocks + {p.gl j} +
      ({p.gl j} : Multiset B.C.Block).map B.C.dualConj := by
    rw [p.blocks, single hp p.gl j, single hp (B.C.dualConj ∘ p.gl) j,
      Multiset.map_singleton, Function.comp_apply]
  have deg : x.G.degree = p.residual.G.degree + 2 * B.C.dim b := by
    rw [← B.degree x, blocks, ← B.degree p.residual, Multiset.map_singleton, p.selfDual, hdim]
    simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, two_mul, add_assoc]
  obtain ⟨y,hy,ey⟩ := select H x L {b} m (fun a ha => (hc a).mpr (hg a ha)) (by
    rw [Multiset.map_singleton, hself]
    simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton] at hd ⊢
    omega) (by
    intro hk
    rw [H.pairDet hk, he hk, blocks, H.pairDet hk])
  rw [Multiset.map_singleton,hself] at ey
  have dy : y.G.degree = u.G.degree + 2 * B.C.dim b := by
    rw [← B.degree y, ey, du]
    simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, two_mul, add_assoc]
  have same := square p.same hy.same hu.same
  obtain ⟨f,hf,hf'⟩ := placements (B := B) y u b (fun a =>
    (H.sign x y hy a).symm.trans ((hc a).trans (H.sign _ _ hu a))) (by rw [ey,eu])
  let q : B.Presentation y := {
    residual := u
    same := same
    t := 1
    gl := fun _ => b
    selfDual := fun _ => hself
    balance := by simpa using dy
    boundary := by
      intro hz _
      apply hb
      rw [← du,hz]
      rfl
    empty := by omega
    blocks := by
      rw [single rfl (fun _ : Fin 1 => b) 0, single rfl (B.C.dualConj ∘ fun _ : Fin 1 => b) 0,
        Function.comp_apply,hself,eu,ey]
    places := f
    keeps := hf
    inserts := hf' }
  exact ⟨y,q,rfl,fun _ => rfl,hy,hu,by omega,by change _ = u.G.degree + _; omega,eu,bad,ey⟩

end Langlands.Endoscopy.CoTempered
