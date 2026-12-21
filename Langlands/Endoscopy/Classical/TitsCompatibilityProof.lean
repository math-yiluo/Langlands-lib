import Langlands.Endoscopy.Classical.TitsCompatibility
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof
import Langlands.Endoscopy.Classical.TitsMatrixProof

/-! # Absolute roots and the target-side factor for the classical Tits matrices -/

namespace Langlands.Endoscopy.ClassicalTits

open scoped Pointwise

universe u

variable {n : ℕ} {k : Kind} {a b : Signed n} {r s : Lattice n}

namespace Coroot

private theorem dual_dual (k : Kind) : k.dual.dual = k := by cases k <;> rfl

/-- The two integral rescalings, with denominators cleared. -/
private theorem positive_pair (hr : r ∈ positive k n) :
    ∃ s ∈ positive k.dual n, dotProduct r s = 2 ∧
      dotProduct r r ≠ 0 ∧ dotProduct s s ≠ 0 ∧
      (∀ i, dotProduct r r * s i = 2 * r i) ∧ (∀ i, dotProduct s s * r i = 2 * s i) := by
  have ax (i : Fin n) (x : Lattice n) : dotProduct (axis i) x = x i := by
    simp [axis, single_dotProduct]
  rcases positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨hk, i, j, hij, rfl⟩ |
      ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
  · refine ⟨_, positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩), ?_⟩
    simp [sub_dotProduct, ax, axis_apply, hij.ne, hij.ne']
  · have hd : k.dual ≠ .linear := by cases k <;> simp_all [Kind.dual]
    refine ⟨_, positive_iff.mpr (.inr (.inl ⟨hd, i, j, hij, rfl⟩)), ?_⟩
    simp [add_dotProduct, ax, axis_apply, hij.ne, hij.ne']
  · refine ⟨axis i, positive_iff.mpr (.inr (.inr (.inr ⟨rfl, i, rfl⟩))), ?_⟩
    simp only [add_dotProduct, ax, Pi.add_apply, axis_apply, ↓reduceIte]
    exact ⟨by decide, by decide, by decide, fun j => by omega, fun j => by omega⟩
  · refine ⟨axis i + axis i, positive_iff.mpr (.inr (.inr (.inl ⟨rfl, i, rfl⟩))), ?_⟩
    simp only [add_dotProduct, ax, Pi.add_apply, axis_apply, ↓reduceIte]
    exact ⟨by decide, by decide, by decide, fun j => by omega, fun j => by omega⟩

private theorem counterpart_eq (hn : dotProduct r r ≠ 0)
    (he : ∀ i, dotProduct r r * s i = 2 * r i) : counterpart r = s := by
  funext i
  unfold counterpart
  rw [← he i, Int.mul_ediv_cancel_left _ hn]

/-- Duality takes the positive system to the positive system of the dual kind. -/
theorem counterpart_positive (hr : r ∈ positive k n) : counterpart r ∈ positive k.dual n := by
  obtain ⟨s, hs, _, hn, _, he, _⟩ := positive_pair hr
  rwa [counterpart_eq hn he]

private theorem act_norm (g : Signed n) (x : Lattice n) :
    dotProduct (g.act x) (g.act x) = dotProduct x x := by
  unfold dotProduct
  rw [← Equiv.sum_comp g.perm (fun i => g.act x i * g.act x i)]
  apply Finset.sum_congr rfl
  intro i _
  cases h : g.flip i <;> simp [Signed.act, h]

/-- Duality commutes with arbitrary signed permutations, including those
that need not preserve the root system of the given kind. -/
theorem counterpart_properties (hr : r ∈ positive k n ∪ -positive k n) :
    counterpart (counterpart r) = r ∧ dotProduct r (counterpart r) = 2 ∧
    counterpart (-r) = -counterpart r ∧ ∀ g : Signed n,
      counterpart (g.act r) = g.act (counterpart r) := by
  obtain ⟨s, hp, hn, hm, he, hf⟩ : ∃ s : Lattice n, dotProduct r s = 2 ∧
      dotProduct r r ≠ 0 ∧ dotProduct s s ≠ 0 ∧
      (∀ i, dotProduct r r * s i = 2 * r i) ∧ (∀ i, dotProduct s s * r i = 2 * s i) := by
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨s, _, hs⟩ := positive_pair h
      exact ⟨s, hs⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_neg.mp h
      obtain ⟨s, _, hs⟩ := positive_pair hx
      exact ⟨-s, by simpa only [neg_dotProduct, dotProduct_neg, neg_neg, Pi.neg_apply,
        mul_neg, neg_inj] using hs⟩
  rw [counterpart_eq hn he]
  refine ⟨counterpart_eq hm hf, hp, counterpart_eq ?_ ?_, fun g => counterpart_eq ?_ ?_⟩
  · simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hn
  · intro i
    simp [neg_dotProduct, dotProduct_neg, he]
  · rwa [act_norm]
  · intro i
    rw [act_norm]
    cases h : g.flip (g.perm.symm i) <;> simp [Signed.act, h, he]

private theorem counterpart_twice (hr : r ∈ positive k n) : counterpart (counterpart r) = r :=
  (counterpart_properties (Finset.mem_union_left _ hr)).1

/-- The three positivity tests transport together. -/
theorem counterpart_returning (hr : r ∈ returning k a b) :
    counterpart r ∈ returning k.dual a b := by
  obtain ⟨h, hm, hp⟩ := Finset.mem_filter.mp hr
  have h₁ := (counterpart_properties (Finset.mem_union_left _ h)).2.2.2 (b.comp a)
  have h₂ := (counterpart_properties (Finset.mem_union_right _
    (Finset.mem_neg'.mpr hm))).2.2.1
  have h₃ := (counterpart_properties (Finset.mem_union_left _ h)).2.2.2 a
  refine Finset.mem_filter.mpr ⟨counterpart_positive h, ?_, ?_⟩
  · rw [← h₃, ← h₂]
    exact counterpart_positive hm
  · rw [← act_comp, ← h₁, act_comp]
    exact counterpart_positive hp

private theorem image_counterpart (S : Kind → Finset (Lattice n))
    (sub : ∀ j, S j ⊆ positive j n)
    (maps : ∀ j, ∀ x ∈ S j, counterpart x ∈ S j.dual) :
    (S k.dual).image counterpart = S k := by
  apply Finset.Subset.antisymm
  · rw [Finset.image_subset_iff]
    simpa only [dual_dual] using maps k.dual
  · intro x hx
    exact Finset.mem_image.mpr ⟨_, maps k x hx, counterpart_twice (sub k hx)⟩

theorem image_positive_counterpart (k : Kind) (n : ℕ) :
    (positive k.dual n).image counterpart = positive k n :=
  image_counterpart (fun j => positive j n) (fun _ => Finset.Subset.refl _)
    (fun _ _ h => counterpart_positive h)

theorem image_returning_counterpart (k : Kind) (a b : Signed n) :
    (returning k.dual a b).image counterpart = returning k a b :=
  image_counterpart (fun j => returning j a b) (fun _ => Finset.filter_subset _ _)
    (fun _ _ h => counterpart_returning h)

/-- The integral exponent as a sum indexed by absolute roots. -/
theorem defect_eq_sum_counterpart (k : Kind) (a b : Signed n) :
    defect k a b = ∑ r ∈ returning k.dual a b, counterpart r := by
  rw [defect, ← image_returning_counterpart]
  apply Finset.sum_image
  intro x hx y hy he
  exact (counterpart_twice (Finset.mem_filter.mp hx).1).symm.trans
    ((congrArg counterpart he).trans (counterpart_twice (Finset.mem_filter.mp hy).1))

private theorem undo_act (g : Signed n) (x : Lattice n) : g.inverse.act (g.act x) = x := by
  funext i
  cases h : g.flip i <;> simp [Signed.inverse, Signed.act, h]

private theorem act_undo (g : Signed n) (x : Lattice n) : g.act (g.inverse.act x) = x := by
  apply act_injective g.inverse
  rw [undo_act]

/-- The endpoint of a returning path starts a returning path under the
inverses taken in reverse order. -/
theorem image_returning_comp (k : Kind) (a b : Signed n) :
    (returning k a b).image (b.comp a).act = returning k b.inverse a.inverse := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, hm, he⟩ := Finset.mem_filter.mp hx
    rw [act_comp, returning, Finset.mem_filter, undo_act, undo_act]
    exact ⟨he, hm, hp⟩
  · intro hy
    obtain ⟨hp, hm, he⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_image.mpr ⟨a.inverse.act (b.inverse.act y), ?_, ?_⟩
    · rw [returning, Finset.mem_filter, act_undo, act_undo]
      exact ⟨he, hm, hp⟩
    · rw [act_comp, act_undo, act_undo]

theorem act_defect (k : Kind) (a b : Signed n) :
    (b.comp a).act (defect k a b) = defect k b.inverse a.inverse := by
  unfold defect
  rw [map_sum, ← image_returning_comp, Finset.sum_image (act_injective _).injOn]

end Coroot

/-- Every occupied row carries the original weight of its column after
transporting the cocharacter. -/
theorem exponent_act_row (ha : a.valid k) (x : Lattice n) (c : Coord k n) :
    exponent k (a.act x) (row k a c) = exponent k x c := by
  rcases coord_cases k c with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨h₁, h₂⟩
  · by_cases hk : k = .linear
    · simp [row_left, ha hk, exponent_left, Signed.act]
    · cases h : a.flip i <;>
        simp [row_left, h, exponent_left, exponent_rev_left k hk, Signed.act]
  · cases h : a.flip i <;>
      simp [row_rev_left k hk, h, exponent_left, exponent_rev_left k hk, Signed.act]
  · rw [row_middle k a c h₁ h₂, exponent_middle k _ c h₁ h₂, exponent_middle k _ c h₁ h₂]

/-- Intertwining holds for every diagonal cocharacter and every unit. -/
theorem matrix_mul_torus {K : Type u} [Field K] (ha : a.valid k) (x : Lattice n) (t : Kˣ) :
    matrix k K a * torus k K x t = torus k K (a.act x) t * matrix k K a := by
  ext i j
  rw [torus, torus, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [matrix]
  split_ifs with h
  · rw [← h, exponent_act_row ha, mul_comm]
  · simp

/-- Agreement of the root and coroot formulas, with the discrepancy moved
to the target torus. -/
theorem compatibility : CompatibilityStatement.{u} := by
  intro k n
  refine ⟨Coroot.image_positive_counterpart k n, fun _ h => Coroot.counterpart_properties h, ?_⟩
  intro a b ha hb
  refine ⟨Coroot.image_returning_counterpart k a b, Coroot.defect_eq_sum_counterpart k a b,
    Coroot.act_defect k a b, ?_⟩
  intro K _ _
  refine ⟨matrix_mul_torus ha, ?_⟩
  rw [matrixProduct k n K a b ha hb, matrix_mul_torus (Coroot.valid_comp ha hb), Coroot.act_defect]

end Langlands.Endoscopy.ClassicalTits
