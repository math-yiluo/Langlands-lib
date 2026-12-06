import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Extremal circle weights in exterior powers -/

open scoped BigOperators TensorProduct

noncomputable section

namespace Langlands.Archimedean

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The space on which the circle acts through the specified integer power. -/
def circleWeightSpace (α : Circle → Module.End ℂ V) (m : ℤ) : Submodule ℂ V :=
  ⨅ z : Circle, Module.End.eigenspace (α z) ((z : ℂ) ^ m)

theorem mem_circleWeightSpace {α : Circle → Module.End ℂ V} {m : ℤ} {v : V} :
    v ∈ circleWeightSpace α m ↔ ∀ z : Circle, α z v = (z : ℂ) ^ m • v := by
  simp only [circleWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

private theorem circle_powers_injective :
    Function.Injective (fun m : ℤ => fun z : Circle => (z : ℂ) ^ m) := by
  intro a b h
  by_contra hab
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  let t := Real.pi / ((a - b : ℤ) : ℝ)
  have he : Circle.exp t ^ a = Circle.exp t ^ b := by
    apply Subtype.ext
    exact congrFun h (Circle.exp t)
  have h₁ : Circle.exp t ^ (a - b) = 1 := by rw [zpow_sub, he, mul_inv_cancel]
  have h₂ : ((a - b : ℤ) : ℝ) * t = Real.pi := by
    dsimp [t]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hd)]
  rw [← Circle.exp_intCast_mul, h₂] at h₁
  exact Circle.exp_pi_ne_one h₁

variable {α : Circle → Module.End ℂ V} {β : Circle → Module.End ℂ W}

/-- A weight space in a weight basis is spanned by the basis vectors of that weight. -/
theorem circleWeightSpace_eq_span_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V) (w : ι → ℤ)
    (hb : ∀ i, b i ∈ circleWeightSpace α (w i)) (m : ℤ) :
    circleWeightSpace α m = Submodule.span ℂ (b '' {i | w i = m}) := by
  classical
  have hcoord (i : ι) (z : Circle) :
      (b.coord i).comp (α z) = ((z : ℂ) ^ w i) • b.coord i := by
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, (mem_circleWeightSpace.mp (hb j)) z, map_smul,
      LinearMap.smul_apply]
    by_cases h : j = i
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm h)]
  apply le_antisymm
  · intro v hv
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : w i = m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hzero : (b.repr v) i = 0 := by
        by_contra hne
        apply hi
        apply circle_powers_injective
        funext z
        apply mul_right_cancel₀ hne
        have he := congrArg (b.coord i) ((mem_circleWeightSpace.mp hv) z)
        rw [← LinearMap.comp_apply _ (α z), hcoord, LinearMap.smul_apply, map_smul] at he
        exact he
      simp [hzero]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hi ▸ hb i

/-- The tensor of two circle-weight vectors has the sum of their weights. -/
theorem tmul_mem_circleWeightSpace {v : V} {x : W} {m l : ℤ}
    (hv : v ∈ circleWeightSpace α m) (hx : x ∈ circleWeightSpace β l) :
    v ⊗ₜ[ℂ] x ∈ circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) (m + l) := by
  rw [mem_circleWeightSpace]
  intro z
  rw [TensorProduct.map_tmul, mem_circleWeightSpace.mp hv z, mem_circleWeightSpace.mp hx z,
    TensorProduct.smul_tmul_smul, zpow_add₀ (Circle.coe_ne_zero z)]

private theorem zpow_sum_finset {ι : Type*} (z : Circle) (w : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, (z : ℂ) ^ w i) = (z : ℂ) ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (Circle.coe_ne_zero z)]

/-- An exterior basis vector has weight equal to the sum of its selected basis weights. -/
theorem exteriorPower_basis_mem_circleWeightSpace {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι ℂ V) (w : ι → ℤ) (hb : ∀ i, b i ∈ circleWeightSpace α (w i))
    {q : ℕ} (s : Set.powersetCard ι q) :
    b.exteriorPower q s ∈ circleWeightSpace (fun z => exteriorPower.map q (α z))
      (∑ i ∈ s.val, w i) := by
  rw [mem_circleWeightSpace]
  intro z
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  have hw (i : Fin q) : α z (b (e i)) = (z : ℂ) ^ w (e i) • b (e i) :=
    mem_circleWeightSpace.mp (hb (e i)) z
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
  change exteriorPower.ιMulti ℂ q (fun i => α z (b (e i))) =
    (z : ℂ) ^ (∑ i ∈ s.val, w i) • exteriorPower.ιMulti ℂ q (fun i => b (e i))
  simp_rw [hw]
  rw [AlternatingMap.map_smul_univ, zpow_sum_finset]
  congr 2
  refine Finset.sum_bij (fun i _ => e i) (fun i _ => ?_)
    (fun i _ j _ hij => e.injective hij) (fun i hi => ?_) (fun _ _ => rfl)
  · exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩
  · obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
    exact ⟨j, Finset.mem_univ _, hj⟩

section PositiveWeights

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (w : ι → ℤ)

/-- The set of indices of the basis vectors of strictly positive weight. -/
def positiveWeightIndices : Finset ι := Finset.univ.filter fun i => 0 < w i

private theorem sum_weights_le_positive (s : Finset ι) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ positiveWeightIndices w, w i := by
  let p := positiveWeightIndices w
  have h₁ : ∑ i ∈ s, w i ≤ ∑ i ∈ s ∩ p, w i := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ p ⊆ s)]
    apply add_le_of_nonpos_left
    refine Finset.sum_nonpos fun i hi => le_of_not_gt fun h => ?_
    have hp : i ∈ p := by simp [p, positiveWeightIndices, h]
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hp⟩)
  exact h₁.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i hi _ =>
    (Finset.mem_filter.mp hi).2.le)

private theorem sum_weights_eq_positive_iff (hzero : ∀ i, w i ≠ 0) (s : Finset ι) :
    (∑ i ∈ s, w i) = (∑ i ∈ positiveWeightIndices w, w i) ↔ s = positiveWeightIndices w := by
  let p := positiveWeightIndices w
  change (∑ i ∈ s, w i) = (∑ i ∈ p, w i) ↔ s = p
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  apply Finset.Subset.antisymm
  · intro i hi
    by_contra hp
    have hwi : w i < 0 := lt_of_le_of_ne (le_of_not_gt fun hpos => by
      exact hp (by simp [p, positiveWeightIndices, hpos])) (hzero i)
    have he := Finset.sum_erase_add _ w hi
    have hb := sum_weights_le_positive w (s.erase i)
    change (∑ j ∈ s.erase i, w j) ≤ (∑ j ∈ p, w j) at hb
    omega
  · intro i hi
    by_contra hs
    have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
    have hb := sum_weights_le_positive w (insert i s)
    rw [Finset.sum_insert hs] at hb
    change w i + (∑ j ∈ s, w j) ≤ (∑ j ∈ p, w j) at hb
    omega

variable (b : Module.Basis ι ℂ V) (hb : ∀ i, b i ∈ circleWeightSpace α (w i))

include hb

/-- All exterior-power weights are bounded above by the sum of the positive weights. -/
theorem exteriorPower_circleWeightSpace_eq_bot_of_lt {q : ℕ} {m : ℤ}
    (hm : (∑ i ∈ positiveWeightIndices w, w i) < m) :
    circleWeightSpace (fun z => exteriorPower.map q (α z)) m = ⊥ := by
  rw [circleWeightSpace_eq_span_basis (b.exteriorPower q)
    (fun s => ∑ i ∈ s.val, w i) (exteriorPower_basis_mem_circleWeightSpace b w hb)]
  have he : {s : Set.powersetCard ι q | (∑ i ∈ s.val, w i) = m} = ∅ := by
    ext s
    exact ⟨fun hs => hm.not_ge (hs ▸ sum_weights_le_positive w s.val), False.elim⟩
  rw [he, Set.image_empty, Submodule.span_empty]

/-- With no zero weights, the sum of the positive weights occurs on a line in
the exterior degree equal to their number. It occurs in no other degree. -/
theorem finrank_exteriorPower_circleWeightSpace_positiveSum
    (hzero : ∀ i, w i ≠ 0) (q : ℕ) :
    Module.finrank ℂ
        (circleWeightSpace (fun z => exteriorPower.map q (α z))
          (∑ i ∈ positiveWeightIndices w, w i)) =
      if q = (positiveWeightIndices w).card then 1 else 0 := by
  classical
  rw [circleWeightSpace_eq_span_basis (b.exteriorPower q)
    (fun s => ∑ i ∈ s.val, w i) (exteriorPower_basis_mem_circleWeightSpace b w hb)]
  split_ifs with h
  · let s₀ : Set.powersetCard ι q := ⟨positiveWeightIndices w, h.symm⟩
    have he : {s : Set.powersetCard ι q | (∑ i ∈ s.val, w i) =
        ∑ i ∈ positiveWeightIndices w, w i} = {s₀} := by
      ext s
      rw [Set.mem_ofPred_eq, sum_weights_eq_positive_iff w hzero, Set.mem_singleton_iff]
      exact ⟨fun hs => Subtype.ext (show s.val = s₀.val from hs), fun hs => congrArg Subtype.val hs⟩
    rw [he, Set.image_singleton]
    exact finrank_span_singleton ((b.exteriorPower q).ne_zero s₀)
  · have he : {s : Set.powersetCard ι q | (∑ i ∈ s.val, w i) =
        ∑ i ∈ positiveWeightIndices w, w i} = ∅ := by
      ext s
      rw [Set.mem_ofPred_eq, sum_weights_eq_positive_iff w hzero]
      exact ⟨fun hs => h (s.prop.symm.trans (congrArg Finset.card hs)), False.elim⟩
    rw [he, Set.image_empty, Submodule.span_empty, finrank_bot]

end PositiveWeights

end Langlands.Archimedean
