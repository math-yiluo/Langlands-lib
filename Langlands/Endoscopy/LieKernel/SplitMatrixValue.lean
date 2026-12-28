import Langlands.Endoscopy.LieKernel.SplitMatrixLocalTest

/-! # The split value of the normalized Lie algebra Fourier kernel of GL₂ -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

variable {F : Type u} [Field F]

/-- Conjugation by the reflection reverses the order of the diagonal entries. -/
theorem smul_diag_swap (a b : F) :
    (mat.symm weylMatrix : rationalPoints (G2 F)) • diagPt a b = diagPt b a := by
  rw [diagPt, diagPt, smul_coord, MulEquiv.apply_symm_apply, weylMatrix_inv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

attribute [local instance] locallyOfFiniteType_G2 measurableSpaceF borelSpaceF secondCountableF
  lam_isAddHaarMeasure t2Space_F isModuleTopology_space

variable {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ) (hP : P.IsKernel)
  (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))

include hP ht

/-- Evaluation of the Weyl expansion on a test isolating the split class. -/
theorem J_hat_local {c d : F} (hcd : c ≠ d) {C : Cartans (G2 F)} {j : Fin C.n}
    (hj : C.point j = diagPt c d) {x : Space (G2 F)} (hx : Regular (G2 F) x)
    (f : SchwartzBruhat (Space (G2 F)))
    (hs : ∀ y, P.J y f ≠ 0 → Regular (G2 F) y ∧ ∃ g, SendsTorus (G2 F) (diagPt c d) y g)
    (hi : ∀ y, P.J y f ≠ 0 → P.iHat x y = P.iHat x (diagPt c d)) :
    P.J x (P.hat f) = (2 : ℂ)⁻¹ * (P.iHat x (diagPt c d) *
      ∫ t : F × F, P.J (diagPt t.1 t.2) f ∂((lam ψ).prod (lam ψ))) := by
  rw [weylSum_diag P ht hcd hj (fun y h => hs y (left_ne_zero_of_mul h))
    (hP.expansion C x hx f)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases h : P.J (diagPt t.1 t.2) f = 0
  · rw [h, zero_mul, mul_zero]
  · rw [hi _ h, mul_comm]

/-- Adding the two ordered Fourier formulas replaces the phase by the symmetric sum. -/
theorem J_hat_sum {a b c d : F} (hab : a ≠ b) (f : SchwartzBruhat (Space (G2 F)))
    (hp : ∀ p s, P.J (diagPt p s) f ≠ 0 → phases ψ a b p s = phases ψ a b c d) :
    P.J (diagPt a b) (P.hat f) + P.J (diagPt b a) (P.hat f) = phases ψ a b c d *
      ∫ t : F × F, P.J (diagPt t.1 t.2) f ∂((lam ψ).prod (lam ψ)) := by
  obtain ⟨dt, hdt⟩ := exists_torusMeasure P hP.coherent
  rw [J_hat_split P dt hdt ht hab f, J_hat_split P dt hdt ht hab.symm f,
    ← integral_add (integrable_phase_J P hP a b f) (integrable_phase_J P hP b a f),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← add_mul]
  change phases ψ a b t.1 t.2 * P.J (diagPt t.1 t.2) f = _
  by_cases h : P.J (diagPt t.1 t.2) f = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hp _ _ h]

/-- The normalized kernel of the trace pairing at two regular diagonal matrices is the sum
of the two Weyl phases, with the positive Fourier sign. -/
theorem iHat_diag {a b c d : F} (hab : a ≠ b) (hcd : c ≠ d) :
    P.iHat (diagPt a b) (diagPt c d) =
      ψ.complex (a * c + b * d) + ψ.complex (a * d + b * c) := by
  obtain ⟨C, j, hj⟩ := exists_cartans_point hP.cartans.some (regular_diag hcd)
  obtain ⟨f, hf, hI, hs, hi, hp⟩ := local_test P hP hab hcd
  have hn := integral_J_ne_zero P hP ht hcd hj f hf hI hs
  have hw : ∀ y, P.iHat (diagPt b a) y = P.iHat (diagPt a b) y := by
    intro y
    have h := hP.invariant (mat.symm weylMatrix) 1 (diagPt a b) y
    rwa [smul_diag_swap, one_smul] at h
  have hi' : ∀ y, P.J y f ≠ 0 → P.iHat (diagPt b a) y = P.iHat (diagPt b a) (diagPt c d) :=
    fun y hy => by rw [hw, hw, hi y hy]
  have h := J_hat_sum P hP ht hab f hp
  rw [J_hat_local P hP ht hcd hj (regular_diag hab) f hs hi,
    J_hat_local P hP ht hcd hj (regular_diag hab.symm) f hs hi', hw] at h
  rw [add_comm (a * d)]
  change P.iHat (diagPt a b) (diagPt c d) = phases ψ a b c d
  apply mul_right_cancel₀ hn
  linear_combination h

end Langlands.Endoscopy.LieKernel.SplitMatrix
