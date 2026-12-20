import Langlands.Endoscopy.Classification.LocalAubertSignStatement

/-! # Pair counts and sign induction on the common packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Parameter.DualPairs
open scoped Classical
universe u v w i g r o l

namespace PacketTable.AubertFamily.Entry
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n} (e : U.Entry) (A : U.Bases)

private theorem count_blocks :
    pairCount U.R.dual ((B.P e.key).blocks.bind U.R.classes) =
      ((B.P e.key).bad.bind U.R.classes).card +
        pairCount U.R.dual (∑ j, (e.row.weights j).classes) := by
  let P := B.P e.key
  have hb : (P.bad.map B.C.dualConj).bind U.R.classes =
      (P.bad.bind U.R.classes).map U.R.dual := by
    rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr e.row.bad
  have hg : (Finset.univ.val.map P.block).bind U.R.classes =
      ∑ j, (e.row.weights j).classes := by
    rw [Multiset.bind_map]
    exact Multiset.bind_congr (fun j _ => e.row.good j)
  have hs : (∑ j, (e.row.weights j).classes).map U.R.dual =
      ∑ j, (e.row.weights j).classes := by
    change Multiset.mapAddMonoidHom U.R.dual _ = _
    simp only [map_sum, Multiset.mapAddMonoidHom_apply, WeightString.classes_stable]
  change pairCount U.R.dual (P.blocks.bind _) = _
  rw [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.add_bind, Multiset.add_bind, hb, hg,
    add_right_comm (P.bad.bind U.R.classes), pairCount_add U.R.invol hs]

private theorem exponent_eq : (e.data A).exponent =
    pairCount U.R.dual ((B.P e.key).blocks.bind U.R.classes) := by
  have hm (j : (B.P e.key).I) : (e.row.weights j).middle =
      if Even (e.length j) then 0 else {e.base A j} := by
    split_ifs with hj
    · exact dite_eq_left hj
    · exact (A _ e.bound e.cotempered).middle j hj
  let S := Finset.univ.image (e.base A)
  have hs : ∀ b ∈ ∑ j, (e.row.weights j).middle, b ∈ S := by
    intro b hb
    obtain ⟨j,hj,h⟩ := Multiset.mem_sum.mp hb
    rw [hm j] at h
    split_ifs at h
    · simp at h
    · exact Finset.mem_image.mpr ⟨j,hj,(Multiset.mem_singleton.mp h).symm⟩
  have hf : ∀ b ∈ S, U.R.dual b = b := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact (A _ e.bound e.cotempered).fixed j
  rw [e.count_blocks, pairCount_classes _ U.R.invol,
    pairCount_fixed _ S U.R.invol hs hf,
    ← pairCount_fixed _ S (D := id) (fun _ => rfl) hs (fun _ _ => rfl), ← add_assoc]
  simp only [SignData.exponent, data, Multiset.map_map, Multiset.bind_map, hm]
  rfl

private theorem star_iff : (e.data A).Star ↔
    e.row.swap.old.pairing e.index
      ((B.P e.key).family.centralRelations.mkQ (B.P e.key).sArthur) =
        U.R.beta (B.P e.key).blocks * e.sign := by
  rw [SignData.Star, e.exponent_eq A, ECR.Parameter.eval_sArthur,
    Finset.prod_filter, SignData.value, data, Multiset.map_map]
  rfl

private theorem terminal_star (h : e.Terminal A) : (e.data A).Star := by
  rw [e.star_iff A, InfinitesimalData.beta, e.count_blocks, h.1, Multiset.zero_bind,
    Multiset.card_zero, zero_add, h.2.1, mul_one, ECR.Parameter.eval_sArthur]
  let Z := A e.key e.bound e.cotempered
  exact (cuspidal_sign e.row.weights (e.base A) U.R.invol Z.fixed Z.middle e.value
    ((B.P e.key).generatorValue_sq _) (by convert h.2.2 using 1)).symm

private theorem star (h : U.Reductions A) : (e.data A).Star := by
  induction e using (measure (fun x : U.Entry => (x.data A).weight)).wf.induction with
  | h x ih =>
    by_cases ht : x.Terminal A
    · exact x.terminal_star A ht
    obtain ⟨y,hs⟩ := h x ht
    exact hs.star_iff.mpr (ih y hs.weight_lt)

end PacketTable.AubertFamily.Entry

theorem localAubertSign : LocalAubertSignStatement.{u,v,w,i,g,r,o,l} := by
  intro W _ _ K B n U A
  refine ⟨fun e => e.exponent_eq A, ?_⟩
  intro h x hx c j
  let e : U.Entry := ⟨x,hx,c,j⟩
  exact (e.star_iff A).mp (e.star A h)

end Langlands.Endoscopy.Classification
