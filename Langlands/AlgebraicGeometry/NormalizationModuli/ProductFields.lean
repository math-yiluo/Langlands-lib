import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Maps

/-! # Combining ideals in fibres over a product of fields -/

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {ι : Type u} (K : ι → Type u) [∀ i, Field (K i)]

/-- All modules over an arbitrary product of fields are flat. -/
theorem flat_pi_fields (M : Type u) [AddCommGroup M] [Module (∀ i, K i) M] :
    Module.Flat (∀ i, K i) M := by
  classical
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x h
  have aux (i : ι) : ∃ g : Fin n → K i, ∀ j, (∑ k, f k i * g k) * f j i = f j i := by
    by_cases he : ∃ k, f k i ≠ 0
    · obtain ⟨k, hk⟩ := he
      exact ⟨fun l => if k = l then (f k i)⁻¹ else 0, fun j => by simp [mul_ite, hk]⟩
    · push Not at he
      exact ⟨0, fun j => by simp [he]⟩
  choose t ht using aux
  let g : Fin n → ∀ i, K i := fun j i => t i j
  have hg (j : Fin n) : (∑ k, f k * g k) * f j = f j := by
    ext i
    simpa only [Pi.mul_apply, Finset.sum_apply] using ht i j
  refine ⟨n, fun i j => (if i = j then 1 else 0) - g i * f j, x, fun i => ?_, fun j => ?_⟩
  · simp_rw [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h]
    simp [ite_smul]
  · simp_rw [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, hg]
    simp [mul_ite]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  {C : ι → Type u} [∀ i, CommRing (C i)] [∀ i, Algebra (K i) (C i)]

/-- Suppose the ground ring maps onto the product of the fields and a finite
algebra surjects onto each corresponding algebra. Arbitrary ideals in the
latter can be lifted simultaneously to one finitely generated ideal. -/
theorem exists_fg_ideal_pi (a : ∀ i, A →+* K i) (b : ∀ i, B →+* C i)
    (ha : Function.Surjective fun r => fun i => a i r) (hb : ∀ i, Function.Surjective (b i))
    (hc : ∀ i r, b i (algebraMap A B r) = algebraMap (K i) (C i) (a i r))
    (I : ∀ i, Ideal (C i)) : ∃ J : Ideal B, J.FG ∧ ∀ i, J.map (b i) = I i := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have span (i : ι) (x : C i) : ∃ w : Fin n → K i, ∑ j, w j • b i (v j) = x := by
    obtain ⟨y, rfl⟩ := hb i x
    obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (show y ∈
      Submodule.span A (Set.range v) from hv.symm ▸ Submodule.mem_top)
    exact ⟨fun j => a i (w j), by simp only [map_sum, Algebra.smul_def, map_mul, hc]⟩
  have lift (x : ∀ i, C i) : ∃ y : B, ∀ i, b i y = x i := by
    choose w hw using fun i => span i (x i)
    choose r hr using fun j => ha (fun i => w i j)
    refine ⟨∑ j, r j • v j, fun i => ?_⟩
    have hr' (j : Fin n) : a i (r j) = w i j := congrFun (hr j) i
    simp only [map_sum, Algebra.smul_def, map_mul, hc, hr']
    simpa only [Algebra.smul_def] using hw i
  let L := fun i => (I i).restrictScalars (K i)
  choose p hp using fun i => (L i).subtype.exists_leftInverse_of_injective (L i).ker_subtype
  choose y hy using fun j => lift (fun i => (p i (b i (v j))).val)
  refine ⟨Ideal.span (Set.range y), Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨n, y, rfl⟩, fun i => ?_⟩
  rw [Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [Function.comp_apply, hy]
    exact (p i _).property
  · intro x hx
    obtain ⟨w, hw⟩ := span i x
    have he : (p i x).val = x := congrArg Subtype.val (DFunLike.congr_fun (hp i) (⟨x, hx⟩ : L i))
    rw [← he, ← hw, map_sum, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, Submodule.coe_smul, Algebra.smul_def]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    exact ⟨j, hy j i⟩

end Langlands.AlgebraicGeometry.NormalizationModuli
