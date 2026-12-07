import Langlands.Covering.KazhdanPatterson.KPMultisegmentRegrouping
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder

/-! # Replacing an adjacent pair in an enumeration of genuine segments -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

private theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

private theorem set_at_append_length {α : Type*} (s t : List α) (a b : α) :
    (s ++ a :: t).set s.length b = s ++ b :: t := by
  induction s with
  | nil => rfl
  | cons x s ih => simpa only [List.cons_append, List.length_cons, List.set_cons_succ]
      using congrArg (List.cons x) ih

/-- Isolate an adjacent pair as one group and every other segment as a singleton. Replacing
that group by any enumeration of the same degree replaces exactly the pair in the list. -/
theorem KPMultisegmentOrdering.exists_flatten_with_adjacent_group
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (s t : List (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (a b : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (h : List.ofFn d.segments = s ++ a :: b :: t) :
    ∃ (C : BlockShape r) (e : ∀ i : Fin C.length,
        KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i)) (j : Fin C.length),
      KPMultisegmentOrdering.flatten C e = d ∧ List.ofFn (e j).segments = [a, b] ∧
      (∀ i, i ≠ j → ∃ x, List.ofFn (e i).segments = [x]) ∧
      ∀ g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size j),
        List.ofFn (KPMultisegmentOrdering.flatten C (Function.update e j g)).segments =
          s ++ List.ofFn g.segments ++ t := by
  let p := s.map (fun x => [x])
  let q := t.map (fun x => [x])
  let gs := p ++ [a, b] :: q
  have hflat : gs.flatten = s ++ a :: b :: t := by
    simp only [gs, p, q, List.flatten_append, List.flatten_cons, flatten_map_singleton]
    rfl
  have hne : ∀ g ∈ gs, g ≠ [] := by
    intro g hg
    simp only [gs, p, q, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with ⟨x, -, rfl⟩ | rfl | ⟨x, -, rfl⟩ <;> simp
  have hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum = r := by
    rw [KPMultisegment.sum_degree_flatten, hflat, ← h]
    exact d.multisegment_degree
  let C := kpGroupShape gs hne hsum
  let e := kpGroupOrdering gs hne hsum
  let j : Fin C.length := ⟨p.length, by change p.length < gs.length; simp [gs]⟩
  have he (i : Fin C.length) : List.ofFn (e i).segments = gs.get i := List.ofFn_get _
  refine ⟨C, e, j, ?_, ?_, ?_, ?_⟩
  · apply KPMultisegmentOrdering.ext_of_ofFn_eq
    rw [ofFn_flatten_kpGroupOrdering, hflat, h]
  · rw [he]
    change (p ++ [a, b] :: q)[p.length] = [a, b]
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  · intro i hi
    rw [he]
    have hin : i.val ≠ p.length := fun hval => hi (Fin.ext hval)
    change ∃ x, (p ++ [a, b] :: q)[i.val] = [x]
    by_cases hlt : i.val < p.length
    · rw [List.getElem_append_left hlt]
      simp only [p, List.getElem_map]
      exact ⟨_, rfl⟩
    · have hge : p.length ≤ i.val := Nat.le_of_not_gt hlt
      rw [List.getElem_append_right hge]
      suffices ∀ k (hk : k < ([a, b] :: q).length), k ≠ 0 → ∃ x, ([a, b] :: q)[k] = [x] from
        this _ _ (by omega)
      intro k hk hk0
      cases k with
      | zero => exact (hk0 rfl).elim
      | succ k =>
        simp only [List.getElem_cons_succ, q, List.getElem_map]
        exact ⟨_, rfl⟩
  · intro g
    rw [KPMultisegmentOrdering.ofFn_flatten]
    have hu : (List.ofFn fun i : Fin C.length =>
        List.ofFn (Function.update e j g i).segments) =
        gs.set j.val (List.ofFn g.segments) := by
      apply List.ext_getElem (by simp [C, kpGroupShape])
      intro k h₁ h₂
      let i : Fin C.length := ⟨k, by simpa only [List.length_ofFn] using h₁⟩
      rw [List.getElem_ofFn]
      change List.ofFn (Function.update e j g i).segments = _
      by_cases hij : i = j
      · have hk : k = j.val := congrArg Fin.val hij
        have hself : List.ofFn (Function.update e j g i).segments = List.ofFn g.segments := by
          rw [hij, Function.update_self]
        rw [hself]
        simp [hk]
      · have hk : k ≠ j.val := fun hval => hij (Fin.ext hval)
        rw [Function.update_of_ne hij, he]
        simp only [List.getElem_set, ite_eq_right (Ne.symm hk)]
        exact List.get_eq_getElem
    rw [hu]
    change ((p ++ [a, b] :: q).set p.length (List.ofFn g.segments)).flatten = _
    simp only [set_at_append_length, List.flatten_append, List.flatten_cons, p, q,
      flatten_map_singleton, List.append_assoc]

section ScalarProducts

variable [NeZero n]

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

private abbrev Seg := KPCuspidalSegment.{u, u} hn hA K H c D ε
local notation "Segment" => (Seg (F := F) (n := n) (hn := hn) (hA := hA)
  (K := K) (H := H) (c := c) (D := D) (ε := ε))

private abbrev MemberClass := Σ s : ℕ, letI := (D s).topology
  SmoothRep.IsoClass.{0, u, u} ℂ (G s).Extension

namespace KPCuspidalSegment

/-- The multiset of rank-indexed isomorphism classes of the members of a segment. -/
noncomputable def memberMultiset (A : Segment) :
    Multiset (MemberClass (K := K) (H := H) (c := c) (D := D)) :=
  List.ofFn (fun i : Fin A.val.length => A.memberClass i)

omit [NeZero n] in
private theorem mem_memberMultiset (A : Segment) (x : MemberClass (K := K) (H := H) (c := c) (D := D)) :
    x ∈ A.memberMultiset ↔ x ∈ A.val.support := by
  simp only [memberMultiset, Multiset.mem_coe, List.mem_ofFn']
  rfl

private theorem memberMultiset_nodup (b : Fˣ)
    (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    (A : Segment) :
    A.memberMultiset.Nodup :=
  Multiset.coe_nodup.mpr
    (List.nodup_ofFn_ofInjective ((A.memberClass_injective b hb).comp Fin.val_injective))

private theorem memberMultiset_eq_union {E B U : Segment} (b : Fˣ)
    (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    [DecidableEq (MemberClass (K := K) (H := H) (c := c) (D := D))]
    (hU : U.val.support = E.val.support ∪ B.val.support) :
    U.memberMultiset = E.memberMultiset ∪ B.memberMultiset := by
  refine (Multiset.Nodup.ext (memberMultiset_nodup b hb U)
    (Multiset.nodup_union.mpr ⟨memberMultiset_nodup b hb E, memberMultiset_nodup b hb B⟩)).mpr ?_
  intro x
  simp only [mem_memberMultiset, Multiset.mem_union, hU, Set.mem_union]

omit [NeZero n] in
private theorem prod_memberMultiset_map (A : Segment) (a : Fˣ) :
    (A.memberMultiset.map (scalarPowerClassValue G D n a)).prod = segmentScalarProduct a A := by
  simp only [memberMultiset, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
    Function.comp_def, segmentScalarProduct]

/-- The union and intersection replacement of a weakly preceding pair preserves
its small-centre scalar product. -/
theorem segmentScalarProduct_mul_eq_of_union_inter {A E B U J : Segment}
    (hExp : ∀ (Δ Δ' : Segment) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a b : Fˣ) (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    (hAE : A.IsWeaklyEquivalent E) (hU : U.val.support = E.val.support ∪ B.val.support)
    (hJ : J.val.support = E.val.support ∩ B.val.support) :
    segmentScalarProduct a A * segmentScalarProduct a B =
      segmentScalarProduct a J * segmentScalarProduct a U := by
  classical
  have hUm := memberMultiset_eq_union b hb hU
  have hJm : J.memberMultiset = E.memberMultiset ∩ B.memberMultiset := by
    refine (Multiset.Nodup.ext (memberMultiset_nodup b hb J)
      ((memberMultiset_nodup b hb E).inter B.memberMultiset)).mpr ?_
    intro x
    simp only [mem_memberMultiset, Multiset.mem_inter, hJ, Set.mem_inter_iff]
  have h := Multiset.union_add_inter E.memberMultiset B.memberMultiset
  rw [← hUm, ← hJm, Multiset.add_comm U.memberMultiset] at h
  have hv := congrArg (fun m => (m.map (scalarPowerClassValue G D n a)).prod) h.symm
  rw [segmentScalarProduct_eq_of_weakEquivalence hExp a b hb hAE]
  simpa only [Multiset.map_add, Multiset.prod_add, prod_memberMultiset_map] using hv

/-- When the intersection is empty, the union alone has the small-centre scalar product
of the pair. -/
theorem segmentScalarProduct_mul_eq_of_union_disjoint {A E B U : Segment}
    (hExp : ∀ (Δ Δ' : Segment) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a b : Fˣ) (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    (hAE : A.IsWeaklyEquivalent E) (hU : U.val.support = E.val.support ∪ B.val.support)
    (hdis : E.val.support ∩ B.val.support = ∅) :
    segmentScalarProduct a A * segmentScalarProduct a B = segmentScalarProduct a U := by
  classical
  have hUm := memberMultiset_eq_union b hb hU
  have hzero : E.memberMultiset ∩ B.memberMultiset = 0 := by
    refine (Multiset.Nodup.ext ((memberMultiset_nodup b hb E).inter B.memberMultiset)
      Multiset.nodup_zero).mpr ?_
    intro x
    rw [Multiset.mem_inter, mem_memberMultiset, mem_memberMultiset, ← Set.mem_inter_iff, hdis]
    simp
  have h := Multiset.union_add_inter E.memberMultiset B.memberMultiset
  rw [← hUm, hzero, add_zero] at h
  have hv := congrArg (fun m => (m.map (scalarPowerClassValue G D n a)).prod) h.symm
  rw [segmentScalarProduct_eq_of_weakEquivalence hExp a b hb hAE]
  simpa only [Multiset.map_add, Multiset.prod_add, prod_memberMultiset_map] using hv

end KPCuspidalSegment

end ScalarProducts

end Langlands.KazhdanPatterson
