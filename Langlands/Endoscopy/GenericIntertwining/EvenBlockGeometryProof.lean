import Langlands.Endoscopy.GenericIntertwining.EvenBlockGeometry
import Langlands.Endoscopy.Classical.TitsBlocksProof
import Langlands.Endoscopy.Classical.TitsEvenGeometryProof
import Langlands.Endoscopy.Classical.TitsEvenRangeProof

/-! # Computing the even orthogonal standard fibres in the flag chart -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight CentralBlocks ArtinBlocks GLBlocks
open EvenOrthogonal (StandardFlag Cuts)
open EvenOrthogonal.MatrixModel (wingAxis)
open BC.Intervals Even Even.Chart
open scoped Classical

universe u v

namespace EvenBlocks

variable {m n : ℕ} {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K] {d : Fˣ}

/-! ### Slots of an interval -/

private lemma slot_inside (c : Cuts n) (k : c.ends) (j : Fin (c.width k)) :
    Inside c k (slot c k j) := by
  have := SplitBC.LeviBlocks.start_lt c k
  have hj : j.val < k.val - c.start k := j.isLt
  change c.start k ≤ c.start k + j.val ∧ c.start k + j.val < k.val
  omega

private lemma slot_injective (c : Cuts n) (k : c.ends) : Function.Injective (slot c k) := by
  intro j l e
  exact Fin.ext (Nat.add_left_cancel (show c.start k + j.val = c.start k + l.val from
    congrArg Fin.val e))

private lemma exists_slot {c : Cuts n} {k : c.ends} {i : Fin n} (hi : Inside c k i) :
    ∃ j, slot c k j = i := by
  obtain ⟨hl, hr⟩ := hi
  exact ⟨⟨i.val - c.start k, by rw [SplitBC.LeviBlocks.width_eq]; omega⟩,
    Fin.ext (Nat.add_sub_of_le hl)⟩

/-! ### Transport by the chart sign change -/

private lemma center_iff {L M : Levi .even n} {a : Signed n} (h : L.Relative M a)
    (x : Lattice n) : a.act x ∈ M.splitCenter ↔ x ∈ L.splitCenter := by
  constructor
  · rintro ⟨he,hp⟩
    refine ⟨Coroot.act_injective a (by rw [h.2.1,he]),fun z hz => ?_⟩
    rw [← a.dotProduct_act z x]
    exact hp _ (h.2.2 ▸ Finset.mem_image_of_mem a.act hz)
  · rintro ⟨he,hp⟩
    refine ⟨by rw [← h.2.1,he],fun z hz => ?_⟩
    rw [← h.2.2] at hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [Signed.dotProduct_act,hp _ hy]

variable (s : StandardFlag m d) (r : K)

theorem turn_axis (i : Fin (m+1)) : (turn s r).act (axis i) = wingAxis s r i := by
  rw [Coroot.act_axis]
  by_cases h : Turned s r <;> simp [turn, h, wingAxis, Signed.identity, swapLast]

theorem turn_apply (x : ClassicalTits.Lattice (m+1)) (i : Fin (m+1)) : (turn s r).act x i =
    if i.val = m ∧ Turned s r then -(x i) else x i := by
  by_cases h : Turned s r <;> simp [turn,h,Signed.act,Signed.identity,swapLast]

theorem turn_twice (x : ClassicalTits.Lattice (m+1)) : (turn s r).act ((turn s r).act x) = x := by
  rw [turn_eq]
  exact Signed.inverse_act_act (reflect _ _) x

private lemma level_mem : (plain d (chartCuts s)).level ∈ (plain d (chartCuts s)).splitCenter := by
  refine ⟨?_, fun _ hr => (Finset.mem_filter.mp hr).2⟩
  by_cases h : IsSquare d.val
  · simp [plain, h, Signed.act_identity]
  simp only [plain, h, ↓reduceIte]
  exact (Geometry.swap_fix _).mpr (residual _ _ _ (nonsquare_last s h))

private lemma zero_in_chart {x : ClassicalTits.Lattice (m+1)}
    (hx : x ∈ (plain d (chartCuts s)).splitCenter) (i : Fin (m+1))
    (hi : (chartCuts s).last ≤ i.val) : x i = 0 := by
  have ht := (Geometry.tests_iff _ _).mp hx.2
  have hlast : (chartCuts s).last ≤ m := by omega
  have hz (j : Fin (m+1)) (hj : (chartCuts s).last ≤ j.val) :
      (plain d (chartCuts s)).level j = 0 := residual .sp _ _ hj
  have he := ht.1 i (Fin.last m) ((hz i hi).trans (hz _ hlast).symm)
  by_cases h : (chartCuts s).last = m
  · have hs := singleton_nonsquare s h
    have hg : (swapLast _).act x = x := by simpa [plain,hs] using hx.1
    exact he.trans ((Geometry.swap_fix x).mp hg)
  let j : Fin (m+1) := ⟨(chartCuts s).last,by omega⟩
  have hne : j ≠ Fin.last m := fun e => h (congrArg Fin.val e)
  have h₁ := ht.1 j (Fin.last m) ((hz j le_rfl).trans (hz _ hlast).symm)
  have h₂ := ht.2 j (Fin.last m) hne (by rw [hz j le_rfl,hz _ hlast,add_zero])
  omega

private lemma oriented_eval (i : Fin (m+1)) (x : ClassicalTits.Lattice (m+1)) :
    restrict (level s r) (wingAxis s r i) ((turn s r).act x) =
      if x ∈ (plain d (chartCuts s)).splitCenter then x i else 0 := by
  change (if _ then dotProduct (wingAxis s r i) ((turn s r).act x) else 0) = _
  rw [center_iff (turn_relative s r), ← turn_axis, Signed.dotProduct_act]
  simp [axis]

private lemma coord_iff {L : Levi .even n} (j i : Fin n) :
    (coord L j = coord L i ↔ restrict L (axis j) = restrict L (axis i)) ∧
    (coord L j = -coord L i ↔ restrict L (axis j) = -restrict L (axis i)) := by
  have eval (i : Fin n) (x : Lattice n) : restrict L (axis i) x =
      if x ∈ L.splitCenter then x i else 0 := by
    change (if _ then dotProduct (axis i) x else 0) = _
    simp [axis]
  constructor <;> constructor
  · intro h
    funext x
    rw [eval,eval]
    split
    · rename_i hx; exact congrFun h ⟨x,hx⟩
    · rfl
  · intro h
    funext x
    simpa [eval,x.property,coord] using congrFun h x.val
  · intro h
    funext x
    rw [eval,Pi.neg_apply,eval]
    split
    · rename_i hx; exact congrFun h ⟨x,hx⟩
    · exact neg_zero.symm
  · intro h
    funext x
    simpa [eval,x.property,coord] using congrFun h x.val

theorem axis_zero (i : Fin (m+1)) :
    (coord (level s r) i = 0 ↔ (chartCuts s).last ≤ i.val) ∧
    (restrict (level s r) (axis i) = 0 ↔ (chartCuts s).last ≤ i.val) := by
  have h : restrict (level s r) (wingAxis s r i) = 0 ↔ (chartCuts s).last ≤ i.val := by
    constructor
    · intro he
      have he' := congrFun he ((turn s r).act (plain d (chartCuts s)).level)
      rw [oriented_eval,ite_eq_left (level_mem s)] at he'
      exact (zero_iff .sp _ _).mp he'
    · intro hi
      funext x
      rw [← turn_twice s r x,oriented_eval]
      split
      · rename_i hx; exact zero_in_chart s hx i hi
      · rfl
  have ha : restrict (level s r) (axis i) = 0 ↔ (chartCuts s).last ≤ i.val := by
    unfold wingAxis at h
    split at h <;> simpa using h
  refine ⟨Iff.trans ?_ ha,ha⟩
  constructor
  · intro hc
    funext x
    change (if x ∈ (level s r).splitCenter then dotProduct (axis i) x else 0) = 0
    split
    · rename_i hx
      simp only [axis,single_dotProduct,one_mul]
      exact congrFun hc ⟨x,hx⟩
    · rfl
  intro hr
  funext x
  have hx := congrFun hr x.val
  change (if x.val ∈ (level s r).splitCenter then dotProduct (axis i) x.val else 0) = 0 at hx
  simpa [x.property,axis,coord] using hx

variable {s} {k : (chartCuts s).ends} {i : Fin (m+1)}

theorem oriented_eq (hi : Inside (chartCuts s) k i) (j : Fin (m+1)) :
    (restrict (level s r) (wingAxis s r j) = restrict (level s r) (wingAxis s r i) ↔
      Inside (chartCuts s) k j) ∧
    restrict (level s r) (wingAxis s r j) ≠ -restrict (level s r) (wingAxis s r i) := by
  rw [hi.same_iff .sp]
  let x := (plain d (chartCuts s)).level
  constructor
  · constructor
    · intro h
      have he := congrFun h ((turn s r).act x)
      rw [oriented_eval,oriented_eval,ite_eq_left (level_mem s),ite_eq_left (level_mem s)] at he
      exact he
    intro h
    funext y
    rw [← turn_twice s r y,oriented_eval,oriented_eval]
    split
    · rename_i hy; exact ((Geometry.tests_iff _ _).mp hy.2).1 j i h
    · rfl
  intro h
  have he := congrFun h ((turn s r).act x)
  rw [oriented_eval,Pi.neg_apply,oriented_eval,ite_eq_left (level_mem s),
    ite_eq_left (level_mem s)] at he
  have hj : 0 ≤ x j := nonneg .sp _ _
  have hp : 0 < x i := lt_of_le_of_ne (nonneg .sp _ _)
    (Ne.symm (mt (zero_iff .sp _ _).mp hi.lt_last.not_ge))
  omega

private lemma axis_injective : Function.Injective (axis (n := n)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [axis, Pi.single_eq_of_ne hne] at this

private lemma mem_even {L : Levi .even n} {a : Lattice n} {χ : Weight n} :
    a ∈ standardLines L χ ↔
      ((∃ j, axis j = a) ∨ (∃ j, -axis j = a)) ∧ restrict L a = χ := by
  simp [standardLines]

variable (s) in
private lemma zero_size : (standardLines (level s r) 0).card =
    2 * (m + 1 - (chartCuts s).last) := by
  let t := BC.Intervals.span (m+1) (chartCuts s).last (m+1)
  let A := t.image axis
  let B := t.image (fun j => -axis j)
  have bound (i : Fin (m+1)) : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have ha (a : ClassicalTits.Lattice (m+1)) : a ∈ A ↔
      ∃ j : Fin (m+1), (chartCuts s).last ≤ j.val ∧ axis j = a := by
    simp [A,t,bound]
  have hb (a : ClassicalTits.Lattice (m+1)) : a ∈ B ↔
      ∃ j : Fin (m+1), (chartCuts s).last ≤ j.val ∧ -axis j = a := by
    simp [B,t,bound]
  have he : standardLines (level s r) 0 = A ∪ B := by
    ext a
    rw [mem_even, Finset.mem_union, ha, hb]
    constructor
    · rintro ⟨⟨j,rfl⟩ | ⟨j,rfl⟩,h⟩
      · exact .inl ⟨j,(axis_zero s r j).2.mp h,rfl⟩
      · rw [map_neg, neg_eq_zero] at h
        exact .inr ⟨j,(axis_zero s r j).2.mp h,rfl⟩
    · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
      · exact ⟨.inl ⟨j,rfl⟩,(axis_zero s r j).2.mpr hj⟩
      · exact ⟨.inr ⟨j,rfl⟩,by rw [map_neg,(axis_zero s r j).2.mpr hj,neg_zero]⟩
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    obtain ⟨j,_,rfl⟩ := (ha _).mp h₁
    obtain ⟨l,_,h⟩ := (hb _).mp h₂
    have := congrFun h j
    by_cases e : j = l <;> simp [axis,e] at this
  have hinj : Function.Injective (fun j : Fin (m+1) => -axis j) :=
    neg_injective.comp axis_injective
  rw [he,Finset.card_union_of_disjoint hd, Finset.card_image_of_injective t axis_injective,
    Finset.card_image_of_injective t hinj,
    show t.card = _ from card_span (chartCuts s).last (le_refl (m+1)),two_mul]

private lemma oriented_equiv (hi : Inside (chartCuts s) k i) :
    ∃ e : Fin ((chartCuts s).width k) ≃
      ↥(standardLines (level s r) (restrict (level s r) (wingAxis s r i))),
      ∀ j, (e j).val = wingAxis s r (slot (chartCuts s) k j) := by
  have hmem (j : Fin ((chartCuts s).width k)) : wingAxis s r (slot (chartCuts s) k j) ∈
      standardLines (level s r) (restrict (level s r) (wingAxis s r i)) := by
    refine mem_even.mpr ⟨?_,(oriented_eq r hi _).1.mpr (slot_inside _ _ _)⟩
    unfold wingAxis
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
  let f (j : Fin ((chartCuts s).width k)) := (⟨_,hmem j⟩ :
    ↥(standardLines (level s r) (restrict (level s r) (wingAxis s r i))))
  have hbij : Function.Bijective f := by
    constructor
    · intro j l h
      have he : wingAxis s r (slot _ k j) = wingAxis s r (slot _ k l) := congrArg Subtype.val h
      rw [← turn_axis,← turn_axis] at he
      exact slot_injective _ _ (axis_injective (Coroot.act_injective _ he))
    rintro ⟨a,ha⟩
    obtain ⟨h,hr⟩ := mem_even.mp ha
    have hex : (∃ j, wingAxis s r j = a) ∨ (∃ j, -wingAxis s r j = a) := by
      rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> by_cases he : j.val = m ∧ Turned s r
      · exact .inr ⟨j,by simp [wingAxis,he]⟩
      · exact .inl ⟨j,by simp [wingAxis,he]⟩
      · exact .inl ⟨j,by simp [wingAxis,he]⟩
      · exact .inr ⟨j,by simp [wingAxis,he]⟩
    rcases hex with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨l,hl⟩ := exists_slot ((oriented_eq r hi j).1.mp hr)
      exact ⟨l,Subtype.ext (congrArg (wingAxis s r) hl)⟩
    · rw [map_neg,neg_eq_iff_eq_neg] at hr
      exact ((oriented_eq r hi j).2 hr).elim
  exact ⟨Equiv.ofBijective f hbij,fun _ => rfl⟩

private lemma sum_axis (c : Cuts n) (k : c.ends) (l : Fin n) :
    (∑ j, axis (slot c k j)) l = if Inside c k l then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hl : Inside c k l
  · obtain ⟨j,rfl⟩ := exists_slot hl
    rw [ite_eq_left hl,Finset.sum_eq_single j]
    · simp [axis]
    · intro m _ hne
      have h : slot c k j ≠ slot c k m := (slot_injective c k).ne hne.symm
      simp [axis,h]
    · simp
  · rw [ite_eq_right hl]
    apply Finset.sum_eq_zero
    intro j _
    have h : l ≠ slot c k j := fun he => hl (he.symm ▸ slot_inside c k j)
    simp [axis,h]

private lemma signed_sum (hi : Inside (chartCuts s) k i) (j : Fin (m+1)) :
    (∑ l, wingAxis s r (slot (chartCuts s) k l)) j =
      (if restrict (level s r) (axis j) = restrict (level s r) (wingAxis s r i)
      then 1 else 0) - (if restrict (level s r) (axis j) = -restrict (level s r) (wingAxis s r i)
      then 1 else 0) := by
  simp only [← turn_axis, ← map_sum,turn_apply,sum_axis]
  rw [turn_axis]
  obtain ⟨he,hn⟩ := oriented_eq r hi j
  by_cases h : j.val = m ∧ Turned s r
  · rw [show wingAxis s r j = -axis j from ite_eq_left h,map_neg,neg_eq_iff_eq_neg] at he
    rw [show wingAxis s r j = -axis j from ite_eq_left h,map_neg,Ne,neg_inj] at hn
    simp [h,he,hn]
  · rw [show wingAxis s r j = axis j from ite_eq_right h] at he hn
    simp [h,he,hn]

private lemma block_sum (hi : Inside (chartCuts s) k i) :
    block (level s r) i = ∑ j, wingAxis s r (slot (chartCuts s) k j) ∨
    block (level s r) i = -∑ j, wingAxis s r (slot (chartCuts s) k j) := by
  by_cases h : i.val = m ∧ Turned s r
  · right
    funext j
    rw [Pi.neg_apply,signed_sum r hi j, show wingAxis s r i = -axis i from ite_eq_left h,
      map_neg,neg_neg,neg_sub]
    simp only [block,(coord_iff (L := level s r) j i).1,(coord_iff (L := level s r) j i).2]
  · left
    funext j
    rw [signed_sum r hi j,show wingAxis s r i = axis i from ite_eq_right h]
    simp only [block,(coord_iff (L := level s r) j i).1,(coord_iff (L := level s r) j i).2]

end EvenBlocks

open EvenBlocks in
theorem evenBlockGeometry : EvenBlockGeometryStatement.{u,v} := by
  intro F _ K _ _ m d s r
  refine ⟨axis_zero s r,zero_size s r,?_⟩
  intro k i hi hj
  have h : Inside (chartCuts s) k i := ⟨hi,hj⟩
  exact ⟨oriented_equiv r h,block_sum r h⟩

end Langlands.Endoscopy.GenericIntertwining
