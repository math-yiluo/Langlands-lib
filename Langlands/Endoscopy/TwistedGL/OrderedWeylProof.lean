import Langlands.Endoscopy.TwistedGL.OrderedWeylStatement
import Langlands.Representation.Classification.ProductLeviMinimalIndex
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # The two orders of the weight spaces and their Weyl permutations -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

namespace Strings

variable {n : ℕ} {B : BlockShape n} (A : Strings B)

/-- Reflecting the position in one summand negates its doubled exponent. -/
theorem weight_rev (i : Fin B.length) (x : A.Position i) :
    A.weight i ⟨x.1, x.2.rev⟩ = -A.weight i x := by
  simp only [weight, Fin.val_rev]
  have := x.2.isLt
  omega

theorem width_neg (i : Fin B.length) (a : ℤ) : A.width i (-a) = A.width i a := by
  symm
  unfold width
  refine Finset.sum_equiv (Equiv.sigmaCongrRight fun _ => Fin.revPerm) ?_ (fun _ _ => rfl)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change A.weight i x = a ↔ A.weight i ⟨x.1, x.2.rev⟩ = -a
  rw [A.weight_rev, neg_inj]

theorem neg_mem_support (i : Fin B.length) {a : ℤ} (ha : a ∈ A.support i) :
    -a ∈ A.support i := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨⟨x.1, x.2.rev⟩, Finset.mem_univ _, A.weight_rev i x⟩

theorem levels_strictAnti (i : Fin B.length) :
    StrictAnti (fun j => (A.levels i j).val) :=
  ((A.support i).orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti

/-- The negatives in the decreasing list exhaust the same support in increasing order. -/
theorem levels_rev (i : Fin B.length) (j : Fin (A.support i).card) :
    (A.levels i j.rev).val = -(A.levels i j).val := by
  have h := Finset.orderEmbOfFin_unique (s := A.support i) rfl
    (f := fun k => -(A.levels i k).val)
    (fun k => A.neg_mem_support i (A.levels i k).property)
    (fun _ _ hkl => neg_lt_neg ((A.levels_strictAnti i) hkl))
  change (A.support i).orderEmbOfFin rfl j.rev.rev = _
  rw [Fin.rev_rev]
  exact (congrFun h j).symm

theorem exponent_flattenBlockEquiv (q : (i : Fin B.length) × Fin (A.rows i).length) :
    A.exponent (B.flattenBlockEquiv A.rows q) = (A.levels q.1 q.2).val :=
  congrArg (fun z : (i : Fin B.length) × Fin (A.rows i).length => (A.levels z.1 z.2).val)
    ((B.flattenBlockEquiv A.rows).symm_apply_apply q)

/-- The first order compares outer blocks, then decreasing doubled exponents. -/
theorem first_lt_iff (i j : Fin A.first.length) :
    i < j ↔ (A.label i).1 < (A.label j).1 ∨
      ((A.label i).1 = (A.label j).1 ∧ A.exponent i > A.exponent j) := by
  obtain ⟨⟨g, p⟩, rfl⟩ := (B.flattenBlockEquiv A.rows).surjective i
  obtain ⟨⟨k, q⟩, rfl⟩ := (B.flattenBlockEquiv A.rows).surjective j
  simp only [B.flattenBlockEquiv_lt_iff, exponent_flattenBlockEquiv, label, Equiv.symm_apply_apply]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  subst k
  exact ((A.levels_strictAnti g).lt_iff_gt (a := q) (b := p)).symm

/-- Sorting a tied pair retains its order by outer block. -/
theorem second_lt_iff (i j : Fin A.second.length) :
    i < j ↔ A.exponent (A.secondOrder i) > A.exponent (A.secondOrder j) ∨
      (A.exponent (A.secondOrder i) = A.exponent (A.secondOrder j) ∧
        (A.label (A.secondOrder i)).1 < (A.label (A.secondOrder j)).1) := by
  have hs := (Tuple.eq_sort_iff' (f := fun k => -A.exponent k) (σ := A.secondOrder)).mp rfl
  refine (hs.lt_iff_lt (a := i) (b := j)).symm.trans ?_
  refine Prod.Lex.toLex_lt_toLex.trans ?_
  change (-A.exponent (A.secondOrder i) < -A.exponent (A.secondOrder j) ∨
    (-A.exponent (A.secondOrder i) = -A.exponent (A.secondOrder j) ∧
      A.secondOrder i < A.secondOrder j)) ↔ _
  rw [neg_lt_neg_iff, neg_inj, A.first_lt_iff]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  rw [h, gt_iff_lt, lt_self_iff_false, and_false, or_false]

/-- Reversal acts on the inner index alone. -/
theorem label_reversal (i : Fin A.first.length) :
    A.label (A.reversal i) = ⟨(A.label i).1, (A.label i).2.rev⟩ :=
  (B.flattenBlockEquiv A.rows).symm_apply_apply _

theorem exponent_reversal (i : Fin A.first.length) :
    A.exponent (A.reversal i) = -A.exponent i := by
  change A.exponent (B.flattenBlockEquiv A.rows ⟨(A.label i).1, (A.label i).2.rev⟩) = _
  rw [A.exponent_flattenBlockEquiv]
  exact A.levels_rev _ _

theorem first_size_eq_width (i : Fin A.first.length) :
    A.first.size i = A.width (A.label i).1 (A.exponent i) := rfl

theorem size_reversal (i : Fin A.first.length) :
    A.first.size (A.reversal i) = A.first.size i := by
  rw [A.first_size_eq_width, A.label_reversal, A.exponent_reversal, A.width_neg]
  rfl

theorem reversal_lt_iff (i j : Fin A.first.length) (hij : i < j) :
    A.reversal j < A.reversal i ↔ (A.label i).1 = (A.label j).1 := by
  rw [A.first_lt_iff, A.label_reversal, A.label_reversal, A.exponent_reversal,
    A.exponent_reversal]
  rcases (A.first_lt_iff i j).mp hij with h | ⟨h, he⟩
  · exact iff_of_false (fun h' => h'.elim h.asymm (fun e => h.ne e.1.symm)) h.ne
  · exact iff_of_true (Or.inr ⟨h.symm, neg_lt_neg he⟩) h

theorem permutedShape_reversal : permutedShape A.first A.reversal = A.first := by
  refine BlockShape.ext_of_size rfl fun i => ?_
  change A.first.size (A.reversal.symm i) = A.first.size i
  exact (A.size_reversal (A.reversal.symm i)).symm.trans
    (congrArg A.first.size (A.reversal.apply_symm_apply i))

/-- In the original first shape, the coordinate permutation moves the block
of a coordinate by the reversal. -/
theorem blockIndex_w₁ (x : Fin n) :
    blockIndex A.first (A.w₁ x) = A.reversal (blockIndex A.first x) := by
  apply Fin.ext
  have h := congrArg (fun D : BlockShape n => (blockIndex D (A.w₁ x)).val)
    A.permutedShape_reversal
  exact h.symm.trans (congrArg Fin.val
    (CuspidalSupport.blockIndex_blockPermutation A.first A.reversal⁻¹ x))

theorem w₁_mem_blockWeyl : A.w₁ ∈ blockWeyl B := by
  intro x
  rw [ProductLeviMinimalIndex.blockIndex_eq_flatten B A.rows (A.w₁ x),
    ProductLeviMinimalIndex.blockIndex_eq_flatten B A.rows x]
  change (A.label (blockIndex A.first (A.w₁ x))).1 = (A.label (blockIndex A.first x)).1
  rw [A.blockIndex_w₁, A.label_reversal]

theorem w₂_eq : A.w₂ = A.second.blockPermutation A.secondOrder⁻¹ :=
  (blockPermutation_permute_symm A.first A.secondOrder).symm

theorem permutedShape_secondOrder : permutedShape A.second A.secondOrder = A.first :=
  permutedShape_reverse A.first A.secondOrder.symm

theorem exponent_gt_of_secondOrder_inversion (i j : Fin A.second.length)
    (hij : i < j) (h : A.secondOrder j < A.secondOrder i) :
    A.exponent (A.secondOrder i) > A.exponent (A.secondOrder j) := by
  refine ((A.second_lt_iff i j).mp hij).resolve_right fun he => ?_
  exact h.asymm ((A.first_lt_iff _ _).mpr (Or.inl he.2))

end Strings

/-- The weight spaces in the two standard orders and the permutations for the GL quotient. -/
theorem orderedWeyl : OrderedWeylStatement := by
  intro n B A
  exact ⟨A.width_neg, A.first_lt_iff, A.second_lt_iff,
    fun i => ⟨A.exponent_reversal i, A.size_reversal i⟩, A.reversal_lt_iff,
    A.w₁_mem_blockWeyl, A.permutedShape_reversal, A.w₂_eq, A.permutedShape_secondOrder,
    A.exponent_gt_of_secondOrder_inversion⟩

end Langlands.Endoscopy.TwistedGL
