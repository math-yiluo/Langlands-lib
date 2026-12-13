import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Algebra.Bilinear

noncomputable section

namespace Langlands

open Finset Function Module

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι]

private def varySlots (L : V [⋀^ι]→ₗ[K] W) (f : V →ₗ[K] V) :
    MultilinearMap K (fun _ : ι => V) W :=
  ∑ i, L.toMultilinearMap.compLinearMap (update (fun _ => LinearMap.id) i f)

private theorem varySlots_apply (L : V [⋀^ι]→ₗ[K] W) (f : V →ₗ[K] V) (x : ι → V) :
    varySlots L f x = ∑ i, L (update x i (f (x i))) := by
  rw [varySlots, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.compLinearMap_apply]
  apply congrArg L
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

/-- The sum of the results of applying an endomorphism in one slot at a time. -/
def alternatingVariation (L : V [⋀^ι]→ₗ[K] W) (f : V →ₗ[K] V) : V [⋀^ι]→ₗ[K] W where
  toMultilinearMap := varySlots L f
  map_eq_zero_of_eq' := by
    intro x i j he hij
    change varySlots L f x = 0
    rw [varySlots_apply, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), ← add_assoc]
    have he' : update x i (f (x i)) = update x j (f (x j)) ∘ Equiv.swap i j := by
      funext a
      by_cases hi : a = i
      · subst a; simp [he]
      by_cases hj : a = j
      · subst a; simp [hij, hij.symm, he]
      simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [he', L.map_swap_add _ hij, zero_add]
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hkj, hki⟩ := mem_erase.mp hk
    exact L.map_eq_zero_of_eq _ (by rw [update_of_ne (mem_erase.mp hki).1.symm,
      update_of_ne hkj.symm, he]) hij

theorem alternatingVariation_apply (L : V [⋀^ι]→ₗ[K] W) (f : V →ₗ[K] V) (x : ι → V) :
    alternatingVariation L f x = ∑ i, L (update x i (f (x i))) := varySlots_apply L f x

/-- With at least as many slots as basis elements, variation acts by the trace. -/
theorem alternatingVariation_eq {J : Type*} [Fintype J] (e : Basis J K V)
    (h : Fintype.card J ≤ Fintype.card ι) (L : V [⋀^ι]→ₗ[K] W) (f : V →ₗ[K] V) :
    alternatingVariation L f = (∑ j, e.repr (f (e j)) j) • L := by
  apply e.ext_alternating
  intro v hv
  let σ := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
    ⟨hv, le_antisymm (Fintype.card_le_of_injective v hv) h⟩)
  rw [alternatingVariation_apply, smul_apply, ← σ.sum_comp, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← e.sum_repr (f (e (v i))), L.map_update_sum, sum_eq_single (v i)]
  · rw [L.map_update_smul, update_eq_self]
    rfl
  · intro j _ hj
    obtain ⟨k, rfl⟩ := σ.surjective j
    have hik : i ≠ k := fun he => hj (he ▸ rfl)
    rw [L.map_update_smul]
    change _ • L (update (e ∘ v) i ((e ∘ v) k)) = _
    rw [L.map_update_self _ hik, smul_zero]
  · simp

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private theorem stdBasis_repr (X : Matrix m m K) (i j : m) :
    (Matrix.stdBasis K m m).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis]

/-- In a square matrix algebra, varying the slots by left multiplication
contributes the size of the matrices times the matrix trace. -/
theorem sum_update_mul_eq_trace (h : Fintype.card m * Fintype.card m ≤ Fintype.card ι)
    (L : (Matrix m m K) [⋀^ι]→ₗ[K] W) (x : ι → Matrix m m K) (y : Matrix m m K) :
    ∑ i, L (update x i (y * x i)) = ((Fintype.card m : K) * y.trace) • L x := by
  have he := alternatingVariation_eq (Matrix.stdBasis K m m) (by rwa [Fintype.card_prod])
    L (LinearMap.mulLeft K y)
  have he' := DFunLike.congr_fun he x
  rw [alternatingVariation_apply, smul_apply, Fintype.sum_prod_type] at he'
  simp only [stdBasis_repr, Matrix.stdBasis_eq_single, LinearMap.mulLeft_apply,
    Matrix.mul_single_apply_same, mul_one, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he'
  exact he'

end Langlands
