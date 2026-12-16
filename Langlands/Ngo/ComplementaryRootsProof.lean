import Langlands.Ngo.ComplementaryRoots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Order

/-! # Products of representatives of complementary roots -/

namespace Langlands.Ngo

open Finset

variable {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {S T : Finset X}
  {A : Type*} [CommRing A]

private lemma liftReflection (h : IsRootSubdatum G H) (j : J) :
    ∃ i, G.root i = H.root j ∧ G.reflection i = H.reflection j := by
  obtain ⟨i, hi, hi'⟩ := h.2 j
  refine ⟨i, hi, ?_⟩
  ext x
  simp only [RootPairing.reflection_apply, RootPairing.coroot', h.1, hi, hi']

private lemma liftWeylAction (h : IsRootSubdatum G H) (w : H.weylGroup) :
    ∃ v : G.weylGroup, ∀ x : X, w • x = v • x := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem j =>
    obtain ⟨i, _, hi⟩ := liftReflection h j
    refine ⟨RootPairing.weylGroup.ofIdx G i, fun x ↦ ?_⟩
    change H.reflection j x = G.reflection i x
    rw [hi]
  | one => exact ⟨1, fun _ ↦ rfl⟩
  | mul u v hu hv ihu ihv =>
    obtain ⟨a, ha⟩ := ihu
    obtain ⟨b, hb⟩ := ihv
    refine ⟨a * b, fun x ↦ ?_⟩
    change ((⟨u, hu⟩ : H.weylGroup) * ⟨v, hv⟩) • x = _
    rw [mul_smul, mul_smul, ha, hb]

private lemma existsHalf [Fintype I] (G : RootDatum I X Y) (H : RootDatum J X Y) :
    ∃ S, IsComplementaryHalf G H S := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let C := Set.range G.root \ Set.range H.root
  have hC : C.Finite := (Set.finite_range G.root).sdiff
  have hneg (x : X) : -x ∈ C ↔ x ∈ C := by
    simp only [C, Set.mem_sdiff, G.neg_mem_range_root_iff, H.neg_mem_range_root_iff]
  refine ⟨hC.toFinset.filter fun x ↦ x < -x, ?_, ?_⟩
  · intro x
    change x ∈ C ↔ _
    simp only [mem_filter, Set.Finite.mem_toFinset, hneg, neg_neg, ← and_or_left]
    refine ⟨fun hx ↦ ⟨hx, lt_or_gt_of_ne ?_⟩, And.left⟩
    obtain ⟨i, rfl⟩ := hx.1
    exact fun he ↦ G.ne_neg i (G.root_eq_neg_iff.mp he)
  · intro x hx hn
    have hlt := (mem_filter.mp hn).2
    rw [neg_neg] at hlt
    exact (mem_filter.mp hx).2.asymm hlt

private lemma opposite_in_diff [DecidableEq X] (hS : IsComplementaryHalf G H S)
    (hT : IsComplementaryHalf G H T) {x : X} (hx : x ∈ S \ T) : -x ∈ T \ S := by
  obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
  have hx' := (hT.1 x).mp ((hS.1 x).mpr (.inl hs))
  exact mem_sdiff.mpr ⟨hx'.resolve_left ht, hS.2 x hs⟩

private lemma changeHalf [DecidableEq X] (hS : IsComplementaryHalf G H S)
    (hT : IsComplementaryHalf G H T) (f : X →+ A) :
    (∏ x ∈ T, f x) = (-1) ^ (S \ T).card * ∏ x ∈ S, f x := by
  have hprod : (∏ x ∈ T \ S, f x) = ∏ x ∈ S \ T, -f x := by
    refine prod_bij' (fun x _ ↦ -x) (fun x _ ↦ -x)
      (fun _ hx ↦ opposite_in_diff hT hS hx) (fun _ hx ↦ opposite_in_diff hS hT hx)
      (fun x _ ↦ neg_neg x) (fun x _ ↦ neg_neg x) ?_
    intro x _
    simp
  rw [← prod_sdiff (show S ∩ T ⊆ T from inter_subset_right),
    ← prod_sdiff (show S ∩ T ⊆ S from inter_subset_left),
    sdiff_inter_self_right, sdiff_inter_self_left, hprod, prod_neg, mul_assoc]

private lemma reflection_mem_range_iff (G : RootDatum I X Y) (i : I) (x : X) :
    G.reflection i x ∈ Set.range G.root ↔ x ∈ Set.range G.root := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ G.mapsTo_reflection_root i hx⟩
  simpa only [G.reflection_same] using G.mapsTo_reflection_root i hx

private lemma reflectedHalf [DecidableEq X] (h : IsRootSubdatum G H)
    (hS : IsComplementaryHalf G H S) (j : J) :
    IsComplementaryHalf G H (S.image (H.reflection j)) := by
  obtain ⟨i, _, hi⟩ := liftReflection h j
  have hG (x : X) : H.reflection j x ∈ Set.range G.root ↔ x ∈ Set.range G.root := by
    rw [← hi, reflection_mem_range_iff]
  have hm (x : X) : x ∈ S.image (H.reflection j) ↔ H.reflection j x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rwa [H.reflection_same]
    · exact fun hx ↦ mem_image.mpr ⟨_, hx, H.reflection_same j x⟩
  constructor
  · intro x
    simpa only [Set.mem_sdiff, hG, reflection_mem_range_iff, hm, map_neg] using hS.1 (H.reflection j x)
  · intro x hx hn
    apply hS.2 _ ((hm x).mp hx)
    simpa only [map_neg] using (hm (-x)).mp hn

/-- The only ambient roots negated by a subsystem reflection belong to the subsystem. -/
private lemma reflection_ne_neg [G.IsReduced] (h : IsRootSubdatum G H) (j : J)
    {x : X} (hx : x ∈ Set.range G.root \ Set.range H.root) : H.reflection j x ≠ -x := by
  obtain ⟨i, hi, hr⟩ := liftReflection h j
  obtain ⟨⟨k, rfl⟩, hk⟩ := hx
  rw [← hr, G.reflection_apply_root]
  intro he
  have hdep : ¬ LinearIndependent ℤ ![G.root k, G.root i] := by
    intro hli
    have hz : (2 : ℤ) • G.root k + (-G.pairing k i) • G.root i = 0 := by
      rw [two_smul, neg_smul, ← sub_eq_add_neg, add_sub_assoc, he, add_neg_cancel]
    exact two_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hz).1
  apply hk
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := G) k i hdep with e | e
  · rw [e, hi]
    exact Set.mem_range_self j
  · rw [e, hi, H.neg_mem_range_root_iff]
    exact Set.mem_range_self j

private lemma reflection_prod [G.IsReduced] (h : IsRootSubdatum G H)
    (hS : IsComplementaryHalf G H S) (j : J) (f : X →+ A) :
    (∏ x ∈ S, f (H.reflection j x)) = ∏ x ∈ S, f x := by
  classical
  let T := S.image (H.reflection j)
  have hT : IsComplementaryHalf G H T := reflectedHalf h hS j
  have hsign : (-1 : A) ^ (S \ T).card = 1 := by
    rw [← prod_const]
    refine prod_involution (fun x _ ↦ -H.reflection j x) (by simp) ?_ ?_ ?_
    · intro x hx _ he
      have hx' := (hS.1 x).mpr (.inl (mem_sdiff.mp hx).1)
      exact reflection_ne_neg h j hx' (neg_eq_iff_eq_neg.mp he)
    · intro x hx
      apply opposite_in_diff hT hS
      obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hs,
        fun hr ↦ ht (mem_image.mpr ⟨_, hr, H.reflection_same j x⟩)⟩
    · intro x _
      simp
  rw [← prod_image (H.reflection j).injective.injOn, changeHalf hS hT, hsign, one_mul]

private lemma weyl_prod [G.IsReduced] (h : IsRootSubdatum G H)
    (hS : IsComplementaryHalf G H S) (f : X →+ A) (w : H.weylGroup) :
    (∏ x ∈ S, f (w • x)) = ∏ x ∈ S, f x := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction generalizing f with
  | mem j => exact reflection_prod h hS j f
  | one => rfl
  | mul u v hu hv ihu ihv =>
    exact (ihv (f.comp u.weightEquiv.toLinearMap.toAddMonoidHom)).trans (ihu f)

private lemma full_prod [Fintype I] [Fintype J] (h : IsRootSubdatum G H)
    (hS : IsComplementaryHalf G H S) (f : X →+ A) :
    (∏ i, f (G.root i)) = (∏ j, f (H.root j)) * (-1) ^ S.card * (∏ x ∈ S, f x) ^ 2 := by
  classical
  have hsub : univ.map H.root ⊆ univ.map G.root := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hx
    obtain ⟨i, hi, _⟩ := h.2 j
    exact mem_map.mpr ⟨i, mem_univ _, hi⟩
  have hneg (x : X) : x ∈ S.image Neg.neg ↔ -x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rwa [neg_neg]
    · exact fun hx ↦ mem_image.mpr ⟨_, hx, neg_neg x⟩
  have hdiff : univ.map G.root \ univ.map H.root = S ∪ S.image Neg.neg := by
    ext x
    rw [mem_sdiff, mem_union, hneg]
    simpa only [mem_map, mem_univ, true_and, Set.mem_sdiff, Set.mem_range] using hS.1 x
  have hd : Disjoint S (S.image Neg.neg) :=
    disjoint_left.mpr fun x hx hn ↦ hS.2 x hx ((hneg x).mp hn)
  rw [← prod_map univ G.root f, ← prod_sdiff hsub, hdiff, prod_union hd,
    prod_image neg_injective.injOn, prod_map]
  simp_rw [map_neg]
  rw [prod_neg, sq]
  ac_rfl

/-- The complementary half product is invariant, and its signed square is the
complementary factor of the full product. -/
theorem complementaryRoots : ComplementaryRootsStatement := by
  intro I J X Y _ _ _ _ G H _ h
  refine ⟨liftWeylAction h, existsHalf G H, ?_⟩
  intro S hS A _ f
  refine ⟨weyl_prod h hS f, ?_, full_prod h hS f⟩
  classical
  intro T hT
  rw [changeHalf hS hT f]
  rcases neg_one_pow_eq_or A (S \ T).card with he | he <;> simp [he]

end Langlands.Ngo
