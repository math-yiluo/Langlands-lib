import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.ChamberMeanPolynomial
import Langlands.Representation.RealReductive.SphericalXiChamberMonotonicity
import Langlands.Representation.RealReductive.SphericalXiChamberPolynomialBoundStatement
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The polynomial bound for the normalized spherical function -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K
local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

private theorem exists_normalizedSphericalXi_length_bound {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split) (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (H : d.split), ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i H • (b i : R.lieAlgebra)) :
    ∃ (C : ℝ) (degree : ℕ), 0 < C ∧ ∀ H : d.split,
      d.normalizedSphericalXi H ≤ C * (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ degree := by
  by_cases hz : d.direction = 0
  · refine ⟨1, 0, zero_lt_one, fun H => ?_⟩
    have h := d.normalizedSphericalXi_le_add b α hpos hroot H (-H) (fun i =>
      False.elim ((hpos i).ne' (by simp [hz])))
    simpa [normalizedSphericalXi] using h
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ d.split))
  let e : E ≃L[ℝ] d.split :=
    LinearEquiv.toContinuousLinearEquiv
      ((WithLp.linearEquiv 2 ℝ _).trans (Module.finBasis ℝ d.split).equivFun.symm)
  let forms (i : Fin n) : E →L[ℝ] ℝ :=
    (α i).toContinuousLinearMap.comp e.toContinuousLinearMap
  let z := e.symm d.direction
  let increment := e.symm ∘ d.sphericalIncrement d.direction
  let f := d.normalizedSphericalXi ∘ e
  have hzE : z ≠ 0 := by
    intro h
    apply hz
    simpa only [z, e.apply_symm_apply, map_zero] using congrArg e h
  have hposE (i : Fin n) : 0 < forms i z := by
    change 0 < α i (e (e.symm d.direction))
    rw [e.apply_symm_apply]
    exact hpos i
  have hmono (H X : E) (hHX : ∀ i, forms i H ≤ forms i X) : f H ≤ f X := by
    have hZ (i : Fin n) : 0 ≤ α i (e X - e H) := by
      rw [map_sub]
      exact sub_nonneg.mpr (hHX i)
    simpa only [f, Function.comp_apply, add_comm (e H), sub_add_cancel] using
      d.normalizedSphericalXi_le_add b α hpos hroot (e H) (e X - e H) hZ
  obtain ⟨B, s₀, hB, hmean⟩ := d.exists_symmetricSphericalIncrement_mean_bound b α hroot d.direction
  obtain ⟨C, degree, hC, hbound⟩ :=
    ConeBarrier.exists_polynomial_bound_of_mean (μ := dk) forms z hzE hposE increment
      (e.symm.continuous.comp (d.continuous_sphericalIncrement d.direction)) 1
      (by simp only [increment, Function.comp_apply, d.sphericalIncrement_one, z])
      (d.sphericalIncrementWeight d.direction) (d.continuous_sphericalIncrementWeight d.direction)
      (d.sphericalIncrementWeight_pos d.direction) (d.integral_sphericalIncrementWeight d.direction)
      f (d.continuous_normalizedSphericalXi.comp e.continuous)
      (fun X => d.normalizedSphericalXi_pos (e X)) hmono hB (s₀ := s₀) (by
        intro X s hs hX
        simpa only [symmetricSphericalIncrementAverage, f, increment, Function.comp_apply,
          map_add, map_neg, e.apply_symm_apply] using hmean (e X) s hs hX)
  let inclusion : d.split →L[ℝ] R.pSpace :=
    LinearMap.toContinuousLinearMap (Submodule.inclusion d.isMaximalAbelian.prop.1)
  let P := inclusion.comp e.toContinuousLinearMap
  have hP : Function.Injective P := by
    intro x y hxy
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun Z : R.pSpace => (Z : R.lieAlgebra)) hxy
  obtain ⟨L, hL, hlength⟩ := R.exists_norm_le_mul_cartanLength_exp P hP
  refine ⟨C * (1 + L) ^ degree, degree, by positivity, fun H => ?_⟩
  let length := R.cartanLength (R.exp (H : R.lieAlgebra))
  have hlength_nonneg : 0 ≤ length := R.cartanLength_nonneg _
  have hnorm := hlength (e.symm H)
  change ‖e.symm H‖ ≤ L * R.cartanLength (R.exp (e (e.symm H) : R.lieAlgebra)) at hnorm
  rw [e.apply_symm_apply] at hnorm
  have hbase : 1 + ‖e.symm H‖ ≤ (1 + L) * (1 + length) := calc
    _ ≤ 1 + L * length := add_le_add le_rfl hnorm
    _ ≤ _ := by nlinarith only [hL.le, hlength_nonneg]
  calc
    d.normalizedSphericalXi H ≤ C * (1 + ‖e.symm H‖) ^ degree := by
      simpa only [f, Function.comp_apply, e.apply_symm_apply] using hbound (e.symm H)
    _ ≤ C * ((1 + L) * (1 + length)) ^ degree :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) hC.le
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The sharp exponential upper bound with a polynomial in Cartan length on the closed
positive chamber. -/
theorem sphericalXiChamberPolynomialBound : SphericalXiChamberPolynomialBoundStatement d := by
  intro n b α hpos hroot
  obtain ⟨C, degree, hC, hbound⟩ := d.exists_normalizedSphericalXi_length_bound b α hpos hroot
  refine ⟨C, degree, hC, fun H _ => ?_⟩
  have hexp : Real.exp (-d.rho H) * Real.exp (d.rho H) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    sphericalXi d (R.exp (H : R.lieAlgebra)) =
        Real.exp (-d.rho H) * d.normalizedSphericalXi H := by
      rw [normalizedSphericalXi, R.exp_neg, sphericalXi_inv, ← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (-d.rho H) * (C * (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ degree) :=
      mul_le_mul_of_nonneg_left (hbound H) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm (Real.exp (-d.rho H)) C]

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
