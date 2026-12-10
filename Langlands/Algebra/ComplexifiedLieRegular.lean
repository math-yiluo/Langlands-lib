import Langlands.Algebra.RealAdjointParameters
import Langlands.Analysis.ComplexPolynomialNonvanishing
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Regular elements of the complexification on a real Lie algebra -/

open Function LieAlgebra LieSubalgebra Module Set TensorProduct
open scoped Cardinal TensorProduct

noncomputable section

namespace Langlands.Algebra

/-- Every regular element generates a Cartan Engel subalgebra. -/
theorem isCartanSubalgebra_engel_of_isRegular {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {x : L} (hx : IsRegular K x) :
    (LieSubalgebra.engel K x).IsCartanSubalgebra := by
  refine ⟨?_, LieSubalgebra.normalizer_engel K x⟩
  apply isNilpotent_of_forall_le_engel
  intro y hy
  let Ex : {engel K z | z ∈ engel K x} := ⟨engel K x, x, self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from this ⟨engel K y, y, hy, rfl⟩
  have hcard : finrank K L ≤ #K := Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp ‹_›)
  apply engel_isBot_of_isMin hcard (engel K x) Ex le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  have hdim : finrank K (engel K x) ≤ finrank K (engel K y) := by
    rw [(isRegular_iff_finrank_engel_eq_rank K x).mp hx]
    exact rank_le_finrank_engel K y
  have hEq : engel K y = engel K x := by
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx hdim
  exact hEq.ge

open Langlands.Analysis

private theorem dense_nonvanishing_complexPolynomial_real {ι : Type*}
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    Dense {a : ι → ℝ | p.eval (fun i ↦ (a i : ℂ)) ≠ 0} := by
  have hb : ∃ b : ι → ℝ, p.eval (fun i ↦ (b i : ℂ)) ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext_set (fun _ : ι ↦ Set.range ((↑) : ℝ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
    intro a ha
    choose b hb using fun i ↦ ha i (mem_univ i)
    have he : a = fun i ↦ (b i : ℂ) := (funext hb).symm
    rw [he, h, map_zero]
  obtain ⟨b, hb⟩ := hb
  intro a
  let ac (i : ι) : ℂ := a i
  let bc (i : ι) : ℂ := b i
  let q := polynomialAlongLine p ac bc
  have hq : q ≠ 0 := by
    intro he
    have h := eval_polynomialAlongLine p ac bc 1
    rw [complexAffineLine_one] at h
    change q.eval 1 = p.eval bc at h
    exact hb (by simpa only [he, Polynomial.eval_zero] using h.symm)
  let r (t : ℝ) (i : ι) := a i + t * (b i - a i)
  have he (t : ℝ) : q.eval (t : ℂ) = p.eval (fun i ↦ (r t i : ℂ)) := by
    rw [eval_polynomialAlongLine]
    apply congrArg (fun y ↦ p.eval y)
    funext i
    simp [complexAffineLine, ac, bc, r]
  let E := {t : ℝ | q.IsRoot (t : ℂ)}
  have hE : E.Countable :=
    (Polynomial.finite_setOfPred_isRoot hq).countable.preimage Complex.ofReal_injective
  have hz : (0 : ℝ) ∈ closure Eᶜ := hE.dense_compl ℝ 0
  have hr : Continuous r := continuous_pi fun i ↦ continuous_const.add
    (continuous_id.mul continuous_const)
  have hclose := mem_closure_image hr.continuousAt hz
  have hz' : r 0 = a := by ext i; simp [r]
  rw [hz'] at hclose
  apply closure_mono ?_ hclose
  rintro _ ⟨t, ht, rfl⟩
  exact fun hp ↦ ht ((he t).trans hp)

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [Fintype ι] [DecidableEq ι]

attribute [local instance] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The rank coefficient of the adjoint characteristic polynomial on the
complexification, in the scalar extension of a real basis. -/
def complexifiedLieRegularPolynomial (b : Basis ι ℝ L) : MvPolynomial ι ℂ :=
  (LinearMap.polyCharpoly (ad ℂ (ℂ ⊗[ℝ] L)).toLinearMap (Algebra.TensorProduct.basis ℂ b)).coeff
    (LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L))

theorem isRegular_one_tmul_iff (b : Basis ι ℝ L) (x : L) :
    IsRegular ℂ ((1 : ℂ) ⊗ₜ[ℝ] x) ↔
      (complexifiedLieRegularPolynomial b).eval (fun i ↦ (b.repr x i : ℂ)) ≠ 0 := by
  rw [isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℂ (Algebra.TensorProduct.basis ℂ b)]
  have h : (↑((Algebra.TensorProduct.basis ℂ b).repr ((1 : ℂ) ⊗ₜ[ℝ] x)) : ι → ℂ) =
      fun i ↦ (b.repr x i : ℂ) := by
    funext i
    rw [Algebra.TensorProduct.basis_repr_tmul]
    simp
  change (complexifiedLieRegularPolynomial b).eval _ ≠ 0 ↔ _
  rw [h]

/-- Real vectors whose images are regular in the complexification form a dense set. -/
theorem dense_isRegular_one_tmul :
    Dense {x : L | IsRegular ℂ ((1 : ℂ) ⊗ₜ[ℝ] x)} := by
  let b := Module.finBasis ℝ L
  have hp : complexifiedLieRegularPolynomial b ≠ 0 :=
    polyCharpoly_coeff_rank_ne_zero ℂ (ℂ ⊗[ℝ] L) (Algebra.TensorProduct.basis ℂ b)
  have h := (dense_nonvanishing_complexPolynomial_real _ hp).preimage
    b.equivFun.toContinuousLinearEquiv.isOpenMap
  apply h.mono
  intro x hx
  apply (isRegular_one_tmul_iff b x).mpr
  change (complexifiedLieRegularPolynomial b).eval (fun i ↦ (b.equivFun x i : ℂ)) ≠ 0 at hx
  rw [Basis.equivFun_apply] at hx
  exact hx

end Langlands.Algebra
