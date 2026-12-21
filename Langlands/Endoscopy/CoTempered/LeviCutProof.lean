import Langlands.Endoscopy.CoTempered.LeviCut
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # Separating the last GL block of a packet presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR
open scoped Classical

universe u v w i g r o

private theorem asSum {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ j ∈ s, ({f j} : Multiset β) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map]
  rfl

private theorem filterGood {C : Catalog.{u,v,w}} (P : ECR.Parameter.{u,v,w,i} C)
    (q : C.Block → Prop) (h : ∀ b, C.goodType P.group b ↔ q b) :
    P.blocks.filter q = Finset.univ.val.map P.block := by
  have hb : P.bad.filter q = 0 := Multiset.filter_eq_nil.mpr fun b hb hq =>
    (P.other b hb).1 ((h b).mpr hq)
  have hd : (P.bad.map C.dualConj).filter q = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact fun hq => (P.other a ha).2 ((h _).mpr hq)
  have hg : (Finset.univ.val.map P.block).filter q = Finset.univ.val.map P.block := by
    apply Multiset.filter_eq_self.mpr
    intro b hb
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hb
    exact (h _).mp (P.good a)
  simp only [ECR.Parameter.blocks, Catalog.expand, Multiset.filter_add, hb, hd, hg, zero_add, add_zero]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

/-- Build a presentation from a nonempty list of blocks and a multiset identity. -/
private theorem makeLevi {n : ℕ} (f : Fin (n+1) → B.C.Block) (same : x.G.SameFamily y.G)
    (par : ∀ b, B.C.goodType (B.P y).group b ↔ B.C.goodType (B.P x).group b)
    (self : ∀ j, B.C.dualConj (f j) = f j)
    (boundary : y.G = Index.splitEven 0 → B.C.dim (f 0) ≠ 1)
    (blocks : (B.P x).blocks = (B.P y).blocks + Finset.univ.val.map f + Finset.univ.val.map f) :
    y.G.degree < x.G.degree ∧ HasLevi B x y f := by
  have bal : x.G.degree = y.G.degree + 2 * (List.ofFn (fun j => B.C.dim (f j))).sum := by
    rw [← B.degree, ← B.degree, blocks, Fin.sum_ofFn, Finset.sum_eq_multiset_sum, two_mul]
    simp [Catalog.dimension, Multiset.map_add, Multiset.sum_add, Function.comp_def,
      add_assoc]
  have pos : 0 < (List.ofFn (fun j => B.C.dim (f j))).sum := by
    rw [Fin.sum_ofFn]
    exact Finset.sum_pos (fun j _ => Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)) Finset.univ_nonempty
  refine ⟨by omega, ?_⟩
  let q := B.C.goodType (B.P x).group
  let lab : (B.P y).I ⊕ ({j // q (f j)} × Bool) → B.C.Block :=
    Sum.elim (B.P y).block (fun j => f j.1.val)
  have vals : Finset.univ.val.map lab = Finset.univ.val.map (B.P x).block := by
    rw [← filterGood (B.P x) q (fun _ => Iff.rfl), blocks, Multiset.filter_add,
      Multiset.filter_add, filterGood (B.P y) q par, Multiset.filter_map, ← Finset.filter_val]
    have hf : ((Finset.univ.filter (q ∘ f)).val.map f) =
        ∑ j : {j // q (f j)}, ({f j.val} : Multiset B.C.Block) := by
      rw [asSum]
      exact Finset.sum_subtype _ (fun j => by simp [Function.comp]) (fun j => ({f j} : Multiset B.C.Block))
    rw [hf, asSum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [lab, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, Finset.sum_add_distrib,
      asSum, add_assoc]
  obtain ⟨e, he⟩ := Langlands.Endoscopy.Parameter.exists_equiv_of_map_univ_eq lab _ vals
  let p : B.Presentation x := {
    residual := y
    same := same
    t := n+1
    gl := f
    selfDual := self
    balance := bal
    boundary := fun hy _ => boundary hy
    empty := fun h => False.elim (Nat.succ_ne_zero _ h)
    blocks := by
      rw [show B.C.dualConj ∘ f = f from funext self]
      exact blocks
    places := e
    keeps := fun j => he (.inl j)
    inserts := fun j b => he (.inr (j, b)) }
  exact ⟨p, rfl, rfl, fun _ => rfl⟩

private theorem sameFamily {Q : Type*} {G H J : Index Q} (h : G.SameFamily H)
    (k : G.SameFamily J) : H.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem castBlocks {α : Type*} {m n : ℕ} (f : Fin m → α) (h : m = n) :
    Finset.univ.val.map f = Finset.univ.val.map (fun j => f (Fin.cast h.symm j)) := by
  subst n
  rfl

/-- Cut off the last GL block over the supplied intermediate parameter. -/
theorem leviCut : LeviCutStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x p n h f keep last y same hi ho middle
  have self : ∀ j, B.C.dualConj (f j) = f j := fun _ => p.selfDual _
  have base : p.residual.G = Index.splitEven 0 → B.C.dim (keep 0) ≠ 1 := by
    intro hy
    have hp : 0 < p.t := by omega
    have eq : keep 0 = p.gl ⟨0, hp⟩ := congrArg p.gl (Fin.ext rfl)
    rw [eq]
    exact p.boundary hy hp
  obtain ⟨lt, inner⟩ := makeLevi keep (sameFamily same p.same) hi (fun j => self j.castSucc) base middle
  have edge : y.G = Index.splitEven 0 → B.C.dim (last 0) ≠ 1 := by
    intro hy
    rw [hy] at lt
    exact (Nat.not_lt_zero _ lt).elim
  have split : Finset.univ.val.map p.gl =
      Finset.univ.val.map keep + Finset.univ.val.map last := by
    rw [castBlocks p.gl h, asSum, Fin.sum_univ_castSucc, asSum, asSum, Fin.sum_univ_one]
  have top : (B.P x).blocks =
      (B.P y).blocks + Finset.univ.val.map last + Finset.univ.val.map last := by
    rw [p.blocks, show B.C.dualConj ∘ p.gl = p.gl from funext p.selfDual, split, middle]
    ac_rfl
  obtain ⟨gt, outer⟩ := makeLevi last same ho (fun _ => self _) edge top
  exact ⟨lt, gt, inner, outer⟩

end Langlands.Endoscopy.CoTempered
