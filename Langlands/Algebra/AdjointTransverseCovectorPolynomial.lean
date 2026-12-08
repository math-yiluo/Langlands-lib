import Langlands.Algebra.AdjointFixedSpacePolynomial
import Langlands.Algebra.ReductiveInvariantForm
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# A homogeneous polynomial positive on transverse covectors
-/

namespace Langlands.Algebra

open LieAlgebra Module
open scoped Nat

noncomputable section

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L] [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "Z" => (center ℝ L : Submodule ℝ L)

/-- The pullback of `adjointFixedSpacePolynomial` to dual-basis coordinates. -/
def adjointTransverseCovectorPolynomial (b : Basis ι ℝ L) (c : Basis κ ℝ Z) :
    MvPolynomial ι ℝ :=
  MvPolynomial.bind₁ ((reductiveToDual c).symm.toLinearMap.toMvPolynomial b.dualBasis b)
    (adjointFixedSpacePolynomial b c)

private theorem isHomogeneous_bind₁_linear {α β : Type*} {p : MvPolynomial α ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : α → MvPolynomial β ℝ) (hq : ∀ i, (q i).IsHomogeneous 1) :
    (MvPolynomial.bind₁ q p).IsHomogeneous n := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro d hd
  rw [MvPolynomial.bind₁_monomial, hp.degree_eq_sum_deg_support hd]
  apply MvPolynomial.IsHomogeneous.C_mul
  apply MvPolynomial.IsHomogeneous.prod
  intro i _
  simpa only [one_mul] using (hq i).pow (d i)

theorem adjointTransverseCovectorPolynomial_isHomogeneous (b : Basis ι ℝ L)
    (c : Basis κ ℝ Z) :
    (adjointTransverseCovectorPolynomial b c).IsHomogeneous ((finrank ℝ L) ! * 2) :=
  isHomogeneous_bind₁_linear (adjointFixedSpacePolynomial_isHomogeneous b c) _
    (LinearMap.toMvPolynomial_isHomogeneous _ _ _)

theorem eval_adjointTransverseCovectorPolynomial (b : Basis ι ℝ L) (c : Basis κ ℝ Z)
    (ξ : Module.Dual ℝ L) :
    MvPolynomial.eval (b.dualBasis.repr ξ) (adjointTransverseCovectorPolynomial b c) =
      MvPolynomial.eval (b.repr ((reductiveToDual c).symm ξ)) (adjointFixedSpacePolynomial b c) := by
  let q := (reductiveToDual c).symm.toLinearMap.toMvPolynomial b.dualBasis b
  change MvPolynomial.aeval (b.dualBasis.repr ξ) (MvPolynomial.bind₁ q _) =
    MvPolynomial.aeval (b.repr ((reductiveToDual c).symm ξ)) _
  rw [MvPolynomial.aeval_bind₁]
  have hcoords (i : ι) :
      MvPolynomial.aeval (b.dualBasis.repr ξ) (q i) = b.repr ((reductiveToDual c).symm ξ) i := by
    simp only [q, MvPolynomial.aeval_eq_eval, LinearMap.toMvPolynomial_eval_eq_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe]
  simp only [hcoords]

/-- Pullback of a covector by a center-fixing Lie automorphism leaves the value unchanged. -/
theorem eval_adjointTransverseCovectorPolynomial_comp_equiv (b : Basis ι ℝ L) (c : Basis κ ℝ Z)
    (e : L ≃ₗ⁅ℝ⁆ L) (he : ∀ z ∈ Z, e z = z) (ξ : Module.Dual ℝ L) :
    MvPolynomial.eval (b.dualBasis.repr (ξ.comp e.toLinearMap)) (adjointTransverseCovectorPolynomial b c) =
      MvPolynomial.eval (b.dualBasis.repr ξ) (adjointTransverseCovectorPolynomial b c) := by
  let x := (reductiveToDual c).symm ξ
  have htransport : (reductiveToDual c).symm (ξ.comp e.toLinearMap) = e.symm x := by
    apply (reductiveToDual c).injective
    rw [LinearEquiv.apply_symm_apply]
    ext y
    change ξ (e y) = reductiveInvariantForm c (e.symm x) y
    rw [← reductiveInvariantForm_apply_equiv c e he (e.symm x) y, e.apply_symm_apply]
    exact (reductiveInvariantForm_symm_apply c ξ (e y)).symm
  have he' : ∀ z ∈ Z, e.symm z = z := by
    intro z hz
    apply e.injective
    exact (e.apply_symm_apply z).trans (he z hz).symm
  rw [eval_adjointTransverseCovectorPolynomial, eval_adjointTransverseCovectorPolynomial,
    htransport]
  exact eval_adjointFixedSpacePolynomial_apply_equiv b c e.symm he' x

/-- The polynomial is positive on nonzero covectors annihilating the orbit range
of an automorphism with complementary abelian fixed space. -/
theorem eval_adjointTransverseCovectorPolynomial_pos (b : Basis ι ℝ L) (c : Basis κ ℝ Z)
    (e : L ≃ₗ⁅ℝ⁆ L) (he : ∀ z ∈ Z, e z = z)
    (hsplit : IsCompl (LinearMap.range (e.toLinearMap - LinearMap.id))
      (LinearMap.ker (e.toLinearMap - LinearMap.id)))
    (habelian : ∀ x y : L, e x = x → e y = y → ⁅x, y⁆ = 0)
    {ξ : Module.Dual ℝ L}
    (hξ : ξ ∈ (LinearMap.range (e.toLinearMap - LinearMap.id)).dualAnnihilator)
    (hξ0 : ξ ≠ 0) :
    0 < MvPolynomial.eval (b.dualBasis.repr ξ) (adjointTransverseCovectorPolynomial b c) := by
  rw [eval_adjointTransverseCovectorPolynomial]
  exact eval_adjointFixedSpacePolynomial_pos b c e hsplit habelian
    ((reductiveToDual_symm_apply_fixed_iff c e he ξ).mpr hξ)
    (fun hx ↦ hξ0 ((reductiveToDual c).symm.map_eq_zero_iff.mp hx))

end

end Langlands.Algebra
