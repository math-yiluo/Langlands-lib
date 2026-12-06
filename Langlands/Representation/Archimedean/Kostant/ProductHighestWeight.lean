import Langlands.Representation.Archimedean.Kostant.Center
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight

/-!
# Highest weights for products of complex matrix Lie algebras

A highest-weight vector is obtained in the eigenspace of the diagonal
grading operator with maximal real part. Each pair of opposite matrix
units gives an `𝔰𝔩₂` calculation for the corresponding weight difference.
-/

set_option autoImplicit false

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

open SpecialLinearWeights (commute_of_lie_eq_zero eigen_shift exists_common_eigenvector map_lie_eq)

variable {I : Type*} [DecidableEq I] {n : I → ℕ}

private theorem lie_unit_of_diagonal (X : GLProd ℂ n)
    (hX : ∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0)
    (i : I) (p q : Fin (n i)) :
    ⁅X, unit ℂ n i p q⁆ = (X i p p - X i q q) • unit ℂ n i p q := by
  rw [lie_unit, Finset.sum_eq_single p, Finset.sum_eq_single q, ← sub_smul]
  · intro b _ hb
    rw [hX i q b (Ne.symm hb), zero_smul]
  · simp
  · intro a _ ha
    rw [hX i a p ha, zero_smul]
  · simp

private theorem unit_diagonal (i j : I) (p : Fin (n i)) (a b : Fin (n j)) (hab : a ≠ b) :
    unit ℂ n i p p j a b = 0 := by
  by_cases h : j = i
  · subst j
    simp only [unit, Pi.single_eq_same, Matrix.single_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact (hab rfl).elim
  · simp [unit, Pi.single_eq_of_ne h]

private theorem lie_unit_opposite (i : I) (p q : Fin (n i)) :
    ⁅unit ℂ n i p q, unit ℂ n i q p⁆ = unit ℂ n i p p - unit ℂ n i q q := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Ring.lie_def, unit]
  · simp [Ring.lie_def, unit, Pi.single_eq_of_ne h]

private theorem weight_difference_nat {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V) (i : I)
    {p q : Fin (n i)} (hpq : p ≠ q) {v : V} (hv : v ≠ 0) {a b : ℂ}
    (hraise : ξ (unit ℂ n i p q) v = 0)
    (hp : ξ (unit ℂ n i p p) v = a • v) (hq : ξ (unit ℂ n i q q) v = b • v) :
    ∃ k : ℕ, a - b = (k : ℂ) := by
  let H := unit ℂ n i p p - unit ℂ n i q q
  have hH : ∀ (j : I) (r s : Fin (n j)), r ≠ s → H j r s = 0 := by
    intro j r s hrs
    change unit ℂ n i p p j r s - unit ℂ n i q q j r s = 0
    rw [unit_diagonal i j p r s hrs, unit_diagonal i j q r s hrs, sub_self]
  have hHp : H i p p = 1 := by
    change unit ℂ n i p p i p p - unit ℂ n i q q i p p = 1
    simp [unit, Ne.symm hpq]
  have hHq : H i q q = -1 := by
    change unit ℂ n i p p i q q - unit ℂ n i q q i q q = -1
    simp [unit, hpq]
  have h₁ : ξ (unit ℂ n i p q) * ξ (unit ℂ n i q p) -
      ξ (unit ℂ n i q p) * ξ (unit ℂ n i p q) = ξ H := by
    rw [map_lie_eq, lie_unit_opposite]
  have h₂ : ξ H * ξ (unit ℂ n i p q) - ξ (unit ℂ n i p q) * ξ H = 2 • ξ (unit ℂ n i p q) := by
    rw [map_lie_eq, lie_unit_of_diagonal H hH, hHp, hHq, show (1 : ℂ) - (-1) = 2 by norm_num,
      map_smul, two_smul, two_nsmul]
  have h₃ : ξ H * ξ (unit ℂ n i q p) - ξ (unit ℂ n i q p) * ξ H =
      -(2 • ξ (unit ℂ n i q p)) := by
    rw [map_lie_eq, lie_unit_of_diagonal H hH, hHp, hHq, show (-1 : ℂ) - 1 = -2 by norm_num,
      map_smul, neg_smul, two_smul, two_nsmul]
  have hHv : ξ H v = (a - b) • v := by
    rw [show H = unit ℂ n i p p - unit ℂ n i q q from rfl, map_sub, LinearMap.sub_apply,
      hp, hq, sub_smul]
  exact (GLReynolds.sl2_nat h₁ h₂ h₃ hv hHv hraise).1

variable [Fintype I]

private theorem exists_productHighestWeight_units {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (v : V) (wt : ∀ i, Fin (n i) → ℂ), v ≠ 0 ∧
      (∀ (i : I) (p q : Fin (n i)), p < q → ξ (unit ℂ n i p q) v = 0) ∧
      (∀ (i : I) (p : Fin (n i)), ξ (unit ℂ n i p p) v = wt i p • v) ∧
      ∀ (i : I) (p q : Fin (n i)), p < q → ∃ k : ℕ, wt i p - wt i q = (k : ℂ) := by
  classical
  let D : GLProd ℂ n := fun i => Matrix.diagonal fun p : Fin (n i) => -(p.val : ℂ)
  have hD : ∀ (i : I) (a b : Fin (n i)), a ≠ b → D i a b = 0 :=
    fun _ _ _ hab => Matrix.diagonal_apply_ne _ hab
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ξ D)
  have hfin := Module.End.finite_hasEigenvalue (ξ D)
  obtain ⟨μ, hμ, hmax⟩ := hfin.toFinset.exists_max_image Complex.re
    ⟨c, hfin.mem_toFinset.mpr hc⟩
  rw [Set.Finite.mem_toFinset] at hμ
  let S := (ξ D).eigenspace μ
  have hraise : ∀ (i : I) (p q : Fin (n i)), p < q →
      ∀ u ∈ S, ξ (unit ℂ n i p q) u = 0 := by
    intro i p q hpq u hu
    by_contra hu₀
    have hrel : ξ D * ξ (unit ℂ n i p q) - ξ (unit ℂ n i p q) * ξ D =
        ((q.val : ℂ) - (p.val : ℂ)) • ξ (unit ℂ n i p q) := by
      rw [map_lie_eq, lie_unit_of_diagonal D hD, map_smul]
      simp [D, sub_eq_add_neg, add_comm]
    have hshift := eigen_shift hrel (Module.End.mem_eigenspace_iff.mp hu)
    have heig : (ξ D).HasEigenvalue (μ + ((q.val : ℂ) - (p.val : ℂ))) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hshift, hu₀⟩)
    have hle := hmax _ (hfin.mem_toFinset.mpr heig)
    have hlt : (p.val : ℝ) < (q.val : ℝ) := by exact_mod_cast hpq
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hle
    linarith
  let T (s : Σ i, Fin (n i)) := ξ (unit ℂ n s.1 s.2 s.2)
  have hcomm (s t : Σ i, Fin (n i)) : Commute (T s) (T t) := by
    apply commute_of_lie_eq_zero ξ
    rw [lie_unit_of_diagonal _ (fun j a b => unit_diagonal s.1 j s.2 a b), sub_self, zero_smul]
  have hstab (s : Σ i, Fin (n i)) (_ : s ∈ Finset.univ) (u : V) (hu : u ∈ S) : T s u ∈ S := by
    have hDT : Commute (ξ D) (T s) := by
      apply commute_of_lie_eq_zero ξ
      rw [lie_unit_of_diagonal D hD, sub_self, zero_smul]
    change u ∈ (ξ D).eigenspace μ at hu
    change T s u ∈ (ξ D).eigenspace μ
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    rw [← Module.End.mul_apply, hDT.eq, Module.End.mul_apply, hu, map_smul]
  obtain ⟨v, hvS, hv, hT⟩ := exists_common_eigenvector T hcomm Finset.univ S hμ hstab
  choose wt hwt using fun s => hT s (Finset.mem_univ s)
  refine ⟨v, fun i p => wt ⟨i, p⟩, hv, fun i p q hpq => hraise i p q hpq v hvS,
    fun i p => hwt ⟨i, p⟩, ?_⟩
  intro i p q hpq
  exact weight_difference_nat ξ i hpq.ne hv (hraise i p q hpq v hvS) (hwt ⟨i, p⟩) (hwt ⟨i, q⟩)

section HighestWeight

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nonzero vector annihilated by all strictly upper triangular matrices, with each
diagonal matrix acting by the pairing of its diagonal entries with `wt`. -/
def IsProductHighestWeightVector (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V)
    (wt : ∀ i, Fin (n i) → ℂ) (v : V) : Prop :=
  v ≠ 0 ∧
    (∀ X : GLProd ℂ n, (∀ (i : I) (a b : Fin (n i)), b ≤ a → X i a b = 0) → ξ X v = 0) ∧
    ∀ X : GLProd ℂ n, (∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0) →
      ξ X v = (∑ i, ∑ p, wt i p * X i p p) • v

/-- Every nonzero finite-dimensional representation of a finite product of complex general
linear Lie algebras has a highest-weight vector. In each factor, its weight has nonnegative
integral differences in upper triangular order. -/
theorem exists_productHighestWeight [FiniteDimensional ℂ V] [Nontrivial V]
    (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (v : V) (wt : ∀ i, Fin (n i) → ℂ), IsProductHighestWeightVector ξ wt v ∧
      ∀ (i : I) (p q : Fin (n i)), p < q → ∃ k : ℕ, wt i p - wt i q = (k : ℂ) := by
  obtain ⟨v, wt, hv, hraise, hdiag, hnat⟩ := exists_productHighestWeight_units ξ
  have expand (X : GLProd ℂ n) :
      (∑ i, ∑ a, ∑ b, X i a b • ξ (unit ℂ n i a b) v) = ξ X v := by
    conv_rhs => rw [← (glBasis ℂ n).sum_repr X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, glBasis_repr,
      glBasis_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine ⟨v, wt, ⟨hv, ?_, ?_⟩, hnat⟩
  · intro X hX
    rw [← expand X]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a < b
    · rw [hraise i a b hab, smul_zero]
    · rw [hX i a b (le_of_not_gt hab), zero_smul]
  · intro X hX
    rw [← expand X, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hdiag, smul_smul, mul_comm]
    · intro b _ hba
      rw [hX i a b hba.symm, zero_smul]
    · simp

end HighestWeight

omit [DecidableEq I] [Fintype I] in
/-- The shift by the half-sum of the positive roots has strictly decreasing real
coordinates in each factor whenever the unshifted differences are nonnegative integers. -/
theorem productHighestWeight_shift_strictAnti {wt : ∀ i, Fin (n i) → ℂ}
    (hwt : ∀ (i : I) (p q : Fin (n i)), p < q → ∃ k : ℕ, wt i p - wt i q = (k : ℂ))
    (i : I) :
    StrictAnti fun p : Fin (n i) => (wt i p + (((n i : ℂ) - 1) / 2 - (p.val : ℂ))).re := by
  intro p q hpq
  obtain ⟨k, hk⟩ := hwt i p q hpq
  have hkRe := congrArg Complex.re hk
  simp only [Complex.sub_re, Complex.natCast_re] at hkRe
  have hlt : (p.val : ℝ) < (q.val : ℝ) := by exact_mod_cast hpq
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

end Langlands.Archimedean.Kostant
