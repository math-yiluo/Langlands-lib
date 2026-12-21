import Langlands.Endoscopy.CoTempered.GoodPartKeys
import Langlands.Endoscopy.CoTempered.MiddleParameters
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # Restoring one GL block at a prescribed residual key -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open scoped Classical
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y z : Key K} {b : B.C.Block}

/-- An enlarged parameter with both copies of the distinguished block. -/
structure Restores (B : PacketTable.{u,v,w,i,g,r,o} K) (z y : Key K) (b : B.C.Block) : Prop where
  index : y.G = enlarge z.G (B.C.dim b)
  blocks : (B.P y).blocks = (B.P z).blocks + {b} + {b}

namespace Restores

variable (H : Restores B z y b)

private theorem degree (G : Index (Quadratic W)) (d : ℕ) :
    (enlarge G d).degree = G.degree + 2*d := by
  cases G <;> simp only [enlarge, Index.degree] <;> omega

private theorem same (G : Index (Quadratic W)) (d : ℕ) : (enlarge G d).SameFamily G := by
  cases G <;> simp [enlarge, Index.SameFamily]

include H in
theorem residual : RankChange y.G z.G := by
  rw [H.index]
  exact ⟨same _ _,_,degree _ _⟩

/-- Select the good occurrences with a predicate from a compatible rank. -/
theorem filter_good {C : ECR.Catalog.{u,v,w}} (P : ECR.Parameter.{u,v,w,i} C)
    (q : C.Block → Prop) [DecidablePred q] (h : ∀ a, q a ↔ C.goodType P.group a) :
    P.blocks.filter q = Finset.univ.val.map P.block := by
  have bad : P.bad.filter q = 0 := Multiset.filter_eq_nil.mpr
    (fun a ha t => (P.other a ha).1 ((h a).mp t))
  have dual : (P.bad.map C.dualConj).filter q = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp ha
    exact fun t => (P.other c hc).2 ((h _).mp t)
  have good : (Finset.univ.val.map P.block).filter q = Finset.univ.val.map P.block := by
    apply Multiset.filter_eq_self.mpr
    intro a ha
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp ha
    exact (h _).mpr (P.good j)
  rw [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.filter_add, Multiset.filter_add,
    bad, dual, good, zero_add, add_zero]

private theorem copies {T : Type*} (q : T → Prop) [DecidablePred q] (a : T) :
    (Finset.univ : Finset ({_j : Fin 1 // q a} × Bool)).val.map (fun _ => a) =
      ({a} : Multiset T).filter q + ({a} : Multiset T).filter q := by
  by_cases h : q a
  · have e : ({a} : Multiset T).filter q = {a} := Multiset.filter_eq_self.mpr (by simpa using h)
    simp [Fintype.card_subtype, h, Multiset.replicate_succ, e, Multiset.singleton_add]
  · have e : ({a} : Multiset T).filter q = 0 := Multiset.filter_eq_nil.mpr (by simpa using h)
    simp [h, e]

include H in
/-- Restore the actual occurrence indices, preserving all copies of the
residual blocks, even when one of them is the distinguished block. -/
theorem presentation (self : B.C.dualConj b = b)
    (sign : ∀ a, B.C.goodType (B.P y).group a ↔ B.C.goodType (B.P z).group a)
    (edge : z.G = Index.splitEven 0 → B.C.dim b ≠ 1) :
    ∃ p : B.Presentation y, p.residual = z ∧ p.t = 1 ∧ ∀ j, p.gl j = b := by
  let q := B.C.goodType (B.P y).group
  let f : (B.P z).I ⊕ ({_j : Fin 1 // q b} × Bool) → B.C.Block :=
    Sum.elim (B.P z).block (fun _ => b)
  have he : Finset.univ.val.map f = Finset.univ.val.map (B.P y).block := by
    rw [map_univ_sum, ← filter_good (B.P y) q (fun _ => Iff.rfl), H.blocks,
      Multiset.filter_add, Multiset.filter_add, filter_good _ _ sign, add_assoc]
    exact congrArg (Finset.univ.val.map (B.P z).block + ·) (copies q b)
  obtain ⟨e,h⟩ := exists_equiv_of_map_univ_eq _ _ he
  let p : B.Presentation y := {
    residual := z
    same := H.residual.same
    t := 1
    gl := fun _ => b
    selfDual := fun _ => self
    balance := by rw [H.index,degree]; simp
    boundary := fun h _ => edge h
    empty := by simp
    blocks := by simp [H.blocks, self]
    places := e
    keeps := fun j => h (.inl j)
    inserts := fun j a => h (.inr (j,a)) }
  exact ⟨p,rfl,rfl,fun _ => rfl⟩

private theorem trans {G H J : Index (Quadratic W)} (h : G.SameFamily H)
    (k : H.SameFamily J) : G.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem ambient (p : B.Presentation x) (one : p.t = 1) (j : Fin p.t)
    (r : RankChange p.residual.G z.G) : RankChange x.G (enlarge z.G (B.C.dim (p.gl j))) := by
  have hs : z.G.SameFamily (enlarge z.G (B.C.dim (p.gl j))) := by
    generalize z.G = G
    cases G <;> simp [enlarge, Index.SameFamily]
  obtain ⟨m,hm⟩ := r.degree
  refine ⟨trans (trans p.same r.same) hs,m,?_⟩
  have hj : (fun k => B.C.dim (p.gl k)) = fun _ : Fin p.t => B.C.dim (p.gl j) := by
    funext k
    rw [show k = j from Fin.ext (by have := k.isLt; have := j.isLt; omega)]
  rw [p.balance,hj,degree]
  simp only [one, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil]
  omega

include H in
theorem change (p : B.Presentation x) (one : p.t = 1) (j : Fin p.t) (eq : p.gl j = b)
    (r : RankChange p.residual.G z.G) : RankChange x.G y.G := by
  rw [H.index, ← eq]
  exact ambient p one j r

/-- A range criterion for adjoining the marked block after a change of
residual parameter. Other paired summands may remain in the residual. -/
theorem of_range (range : StandardRange B) (p : B.Presentation x) (one : p.t = 1)
    (j : Fin p.t) (r : RankChange p.residual.G z.G)
    (det : K = none → B.C.det (B.P z).blocks = B.C.det (B.P p.residual).blocks) :
    ∃ y, Restores B z y (p.gl j) := by
  let L := Finset.univ.val.map (B.P z).block
  let J := (B.P z).bad + {p.gl j}
  have e : L + J + J.map B.C.dualConj = (B.P z).blocks + {p.gl j} + {p.gl j} := by
    unfold L J ECR.Parameter.blocks ECR.Catalog.expand
    rw [Multiset.map_add, Multiset.map_singleton, p.selfDual]
    ac_rfl
  have rr := ambient p one j r
  have good : ∀ a ∈ L, B.C.goodType (B.P x).group a := by
    intro a ha
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp ha
    apply (range.sign x p.residual ⟨p.same,_,p.balance⟩ _).mpr
    exact (range.sign _ _ r _).mpr ((B.P z).good k)
  have dim : B.C.dimension (L + J + J.map B.C.dualConj) = (enlarge z.G (B.C.dim (p.gl j))).degree := by
    rw [e, degree, ← B.degree z, two_mul]
    simp [ECR.Catalog.dimension, add_assoc, add_left_comm]
  have hd (hk : K = none) : B.C.det (L + J + J.map B.C.dualConj) = B.C.det (B.P x).blocks := by
    have pair := range.pairDet hk (B.P z).blocks {p.gl j}
    rw [Multiset.map_singleton, p.selfDual] at pair
    rw [e, pair, det hk, p.blocks, ← Multiset.map_map, range.pairDet hk]
  obtain ⟨y,hy,hb⟩ := range.range x _ rr L J good dim hd
  exact ⟨y,hy,hb.trans e⟩

end Restores
end Langlands.Endoscopy.CoTempered
