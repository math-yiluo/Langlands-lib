import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Adjoint characteristic coefficients on a split abelian fixed space -/

noncomputable section

namespace Langlands.Algebra

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [Fintype ι] [DecidableEq ι]

/-- The coefficient of `T ^ i` in the characteristic polynomial of the adjoint
of the generic Lie algebra element, in coordinates given by `b`. -/
def adjointCharacteristicCoefficient (b : Basis ι k L) (i : ℕ) : MvPolynomial ι k :=
  (LinearMap.polyCharpoly (ad k L).toLinearMap b).coeff i

@[simp] theorem eval_adjointCharacteristicCoefficient (b : Basis ι k L) (i : ℕ) (x : L) :
    MvPolynomial.eval (b.repr x) (adjointCharacteristicCoefficient b i) =
      (ad k L x).charpoly.coeff i :=
  LinearMap.polyCharpoly_coeff_eval _ _ _ _

/-- The coefficient of complementary index `i` has homogeneous degree `d`. -/
theorem adjointCharacteristicCoefficient_isHomogeneous (b : Basis ι k L) {i d : ℕ}
    (hid : i + d = finrank k L) : (adjointCharacteristicCoefficient b i).IsHomogeneous d :=
  LinearMap.polyCharpoly_coeff_isHomogeneous _ _ _ _ hid

/-- The evaluated coefficients are invariant under Lie algebra automorphisms. -/
theorem eval_adjointCharacteristicCoefficient_apply_equiv (b : Basis ι k L)
    (i : ℕ) (e : L ≃ₗ⁅k⁆ L) (x : L) :
    MvPolynomial.eval (b.repr (e x)) (adjointCharacteristicCoefficient b i) =
      MvPolynomial.eval (b.repr x) (adjointCharacteristicCoefficient b i) := by
  have hconj : e.toLinearEquiv.conj (ad k L x) = ad k L (e x) := by
    ext y
    change e ⁅x, e.symm y⁆ = ⁅e x, y⁆
    rw [e.map_lie, e.apply_symm_apply]
  rw [eval_adjointCharacteristicCoefficient, eval_adjointCharacteristicCoefficient,
    ← hconj, e.toLinearEquiv.charpoly_conj]

/-- The coefficients below the leading term vanish together exactly on the
adjoint-nilpotent locus. -/
theorem forall_eval_adjointCharacteristicCoefficient_eq_zero_iff (b : Basis ι k L) (x : L) :
    (∀ i < finrank k L,
      MvPolynomial.eval (b.repr x) (adjointCharacteristicCoefficient b i) = 0) ↔
      IsNilpotent (ad k L x) := by
  simp only [eval_adjointCharacteristicCoefficient]
  constructor
  · intro h
    rw [LinearMap.isNilpotent_iff_charpoly, ← LinearMap.charpoly_natDegree,
      (LinearMap.charpoly_monic _).eq_X_pow_iff_natDegree_le_natTrailingDegree]
    apply Polynomial.le_natTrailingDegree (LinearMap.charpoly_monic _).ne_zero
    simpa only [LinearMap.charpoly_natDegree] using h
  · intro h i hi
    rw [h.charpoly_eq_X_pow_finrank, Polynomial.coeff_X_pow, ite_eq_right hi.ne]

/-- In a Lie algebra with central radical, an adjoint-nilpotent vector in an
abelian fixed space complementary to the shifted range belongs to the center. -/
theorem mem_center_of_isNilpotent_ad_of_split_abelian_fixedSpace [CharZero k]
    [HasCentralRadical k L] (e : L ≃ₗ⁅k⁆ L)
    (hsplit : IsCompl (LinearMap.range (e.toLinearMap - LinearMap.id))
      (LinearMap.ker (e.toLinearMap - LinearMap.id)))
    (habelian : ∀ x y : L, e x = x → e y = y → ⁅x, y⁆ = 0)
    {x : L} (hx : e x = x) (hnil : IsNilpotent (ad k L x)) : x ∈ center k L := by
  let D : L →ₗ[k] L := e.toLinearMap - LinearMap.id
  have hker (y : L) (hy : y ∈ D.ker) : killingForm k L y x = 0 := by
    have hy' : e y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    have hcomm : Commute (ad k L y) (ad k L x) := by
      apply sub_eq_zero.mp
      rw [← Ring.lie_def, ← (ad k L).map_lie, habelian y x hy' hx, map_zero]
    rw [killingForm_apply_apply, ← Module.End.mul_eq_comp]
    exact isNilpotent_iff_eq_zero.mp
      (LinearMap.isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_left hnil))
  have hrange (y : L) (hy : y ∈ D.range) : killingForm k L y x = 0 := by
    obtain ⟨z, rfl⟩ := hy
    change killingForm k L (e z - z) x = 0
    rw [map_sub, LinearMap.sub_apply, ← hx, killingForm_of_equiv_apply, hx, sub_self]
  rw [← HasCentralRadical.radical_eq_center]
  apply killingCompl_top_le_radical k L
  rw [LieIdeal.mem_killingCompl]
  intro y _
  have hy : y ∈ D.range ⊔ D.ker := hsplit.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, LinearMap.add_apply, hrange u hu, hker v hv, add_zero]

end Langlands.Algebra
