import Langlands.Shimura.PEL.HarrisKottwitzUnitaryGeneration
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fin.Rev

/-! # Generation of an antidiagonal matrix order -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {W : Type*} {F : W → Type*} [∀ w, Field (F w)] {n : ℕ}
    (e : A ≃+* (∀ w, Matrix (Fin n) (Fin n) (F w)))

/-- A common matrix unit in all factors of the chart. -/
def chartUnit (i j : Fin n) : A := e.symm (fun _ => Matrix.single i j 1)

@[simp] theorem chartUnit_apply (i j : Fin n) (w : W) :
    e (chartUnit e i j) w = Matrix.single i j 1 := by rw [chartUnit, e.apply_symm_apply]

private theorem chartUnit_mul_zero (i j k l : Fin n) (h : j ≠ k) :
    chartUnit e i j * chartUnit e k l = 0 := by
  apply e.injective
  rw [map_mul, map_zero]
  funext w
  simp only [Pi.mul_apply, chartUnit_apply, Matrix.single_mul_single_of_ne _ _ _ _ h, Pi.zero_apply]

variable {O S : Subalgebra R A} {σ : AlgebraInvolution R A}
    (h : ContainsUnitary O S σ) (T : CentralTraceOne O σ)
    (P : ∀ w, Subring (F w))
    (ho : ∀ x, x ∈ O ↔ ∀ w i j, e x w i j ∈ P w)
    (hs : ∀ i j, σ (chartUnit e i j) = chartUnit e j.rev i.rev)
include h T ho hs

private theorem unit_mem_of_ne (i j : Fin n) (hij : i ≠ j) : chartUnit e i j ∈ S := by
  have hm (a b : Fin n) : chartUnit e a b ∈ O := by
    rw [ho]
    intro w k l
    rw [chartUnit_apply, Matrix.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  apply h.square_zero_mem_of_or T _ (hm i j) (by rw [hs]; exact hm _ _)
    (chartUnit_mul_zero e i j i j hij.symm)
  rw [hs]
  by_cases hi : i.rev = i
  · right
    apply chartUnit_mul_zero
    intro hj
    have hi' := congrArg Fin.val hi
    have hj' := congrArg Fin.val hj
    simp only [Fin.val_rev] at hi' hj'
    omega
  · exact Or.inl (chartUnit_mul_zero _ _ _ _ _ hi)

private theorem unit_mem (i j : Fin n) : chartUnit e i j ∈ S := by
  by_cases hij : i = j
  · subst j
    by_cases h₀ : ∃ k, i ≠ k
    · obtain ⟨k,hk⟩ := h₀
      have he : chartUnit e i i = chartUnit e i k * chartUnit e k i := by
        apply e.injective
        rw [map_mul]
        funext w
        simp only [Pi.mul_apply, chartUnit_apply, Matrix.single_mul_single_same, mul_one]
      rw [he]
      exact S.mul_mem (unit_mem_of_ne e h T P ho hs i k hk) (unit_mem_of_ne e h T P ho hs k i hk.symm)
    · have he : chartUnit e i i = 1 := by
        apply e.injective
        rw [map_one]
        funext w
        ext k l
        have hk : i = k := by by_contra hn; exact h₀ ⟨k,hn⟩
        have hl : i = l := by by_contra hn; exact h₀ ⟨l,hn⟩
        subst k l
        simp
      rw [he]
      exact S.one_mem
  exact unit_mem_of_ne e h T P ho hs i j hij

/-- In a product of matrix rings with the antidiagonal action on common
matrix units, the center of the ambient algebra intersected with the order,
together with the integral unitary group, generates the entire order. -/
theorem ContainsUnitary.matrix_le : O ≤ S := by
  intro x hx
  let a := fun i j : Fin n => e.symm (fun w =>
    algebraMap (F w) (Matrix (Fin n) (Fin n) (F w)) (e x w i j))
  have ha (i j : Fin n) : a i j ∈ S := by
    apply h.central
    · rw [ho]
      intro w k l
      unfold a
      rw [e.apply_symm_apply, Matrix.algebraMap_matrix_apply]
      split_ifs
      · exact (ho _).mp hx w i j
      · exact zero_mem _
    · intro y
      apply e.injective
      unfold a
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact funext fun w => Algebra.commutes (e x w i j) (e y w)
  have he : x = ∑ i, ∑ j, a i j * chartUnit e i j := by
    apply e.injective
    simp only [map_sum, map_mul, a, e.apply_symm_apply]
    funext w
    simp only [Finset.sum_apply, Pi.mul_apply, chartUnit_apply, ← Algebra.smul_def,
      Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ =>
    S.mul_mem (ha i j) (unit_mem e h T P ho hs i j)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
