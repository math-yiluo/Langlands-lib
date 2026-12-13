import Langlands.Representation.RealReductive.FiniteHilbertDual
import Langlands.Representation.RealReductive.CompactCartanWallShift
import Langlands.Representation.RealReductive.RegularCartanCharacterRoundTrip

/-! # The finite-dimensional factor and its dual on a Cartan slice -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)
local notation "W" => rootReflectionGroup H

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {K : Type*} [Fintype K]

/-- Diagonal coefficients of a finite-dimensional representation in a chosen basis. -/
def sliceDiagonal (F : HilbertRepresentation.{v, w} G) (b : Module.Basis K ℂ F.Space)
    (g : G) (i : K) : ℂ := b.coord i (F.action g (b i))

theorem finiteDual_matrix_trace (g : G) :
    Matrix.trace (F.finiteDual.finiteDimensionalMatrix g) =
      Matrix.trace (F.finiteDimensionalMatrix g⁻¹) := by
  let E : Module.Dual ℂ F.Space ≃ₗ[ℂ] StrongDual ℂ F.Space := LinearMap.toContinuousLinearMap
  let A := (F.action g⁻¹).toLinearMap
  have ha : (F.finiteDual.action g).toLinearMap = E.conj (Module.Dual.transpose A) := by
    rfl
  change Matrix.trace (LinearMap.toMatrix (stdOrthonormalBasis ℂ F.finiteDual.Space).toBasis
    (stdOrthonormalBasis ℂ F.finiteDual.Space).toBasis (F.finiteDual.action g).toLinearMap) =
      Matrix.trace (LinearMap.toMatrix (stdOrthonormalBasis ℂ F.Space).toBasis
        (stdOrthonormalBasis ℂ F.Space).toBasis A)
  rw [← LinearMap.trace_eq_matrix_trace, ← LinearMap.trace_eq_matrix_trace, ha]
  exact (LinearMap.trace_conj' (Module.Dual.transpose A) E).trans (LinearMap.trace_transpose' A)

private theorem slice_commute {g : G} (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (y : 𝔱) :
    Commute g (R.cartanSlice 𝔱 y) := by
  have h := R.exp_adjoint_eq g y
  rw [hfix y y.property] at h
  exact (eq_mul_inv_iff_mul_eq.mp h).symm

variable (wts : K → R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ) (b : Module.Basis K ℂ F.Space)
  (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) =
      Complex.exp (wts i (R.cartanSliceEquiv 𝔱 (1 ⊗ₜ[ℝ] y))) • b i)

include hwt in
theorem hasCartanSliceTraceSum_finiteDual {g : G} (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) :
    R.HasCartanSliceTraceSum F.finiteDual g (-wts) (sliceDiagonal F b g⁻¹) := by
  intro y
  have hi : (g * R.cartanSlice 𝔱 y)⁻¹ = g⁻¹ * R.cartanSlice 𝔱 (-y) := by
    rw [(R.slice_commute hfix y).eq, mul_inv_rev]
    exact congrArg (g⁻¹ * ·) (R.exp_neg (y : R.lieAlgebra)).symm
  rw [finiteDual_matrix_trace, hi, R.hasCartanSliceTraceSum_of_weightBasis g⁻¹ wts b hwt (-y)]
  simp only [TensorProduct.tmul_neg, map_neg, Pi.neg_apply, LinearMap.neg_apply, sliceDiagonal]

private theorem eq_of_slice_exp_eq {α β : H →ₗ[ℂ] ℂ}
    (h : ∀ y : 𝔱, Complex.exp (α (e (1 ⊗ₜ[ℝ] y))) = Complex.exp (β (e (1 ⊗ₜ[ℝ] y)))) :
    α = β := by
  obtain ⟨a, rfl⟩ := (R.cartanSliceFormEquiv 𝔱).surjective α
  obtain ⟨b, rfl⟩ := (R.cartanSliceFormEquiv 𝔱).surjective β
  apply congrArg (R.cartanSliceFormEquiv 𝔱)
  ext y
  have he (z : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t • z)) z 0 := by
    simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const z).cexp
  have heq : (fun t : ℝ => Complex.exp (t • a y)) = fun t : ℝ => Complex.exp (t • b y) := by
    funext t
    simpa [LieEquiv.coe_toLinearEquiv] using h (t • y)
  exact (he (a y)).unique (heq.symm ▸ he (b y))

omit [FiniteDimensional ℂ F.Space] [Fintype K] in
include hwt in
private theorem weight_eq_of_coord_ne_zero {g : G} (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {i j : K} (hn : b.coord j (F.action g (b i)) ≠ 0) : wts j = wts i := by
  classical
  apply R.eq_of_slice_exp_eq
  intro y
  let a := fun k => Complex.exp (wts k (e (1 ⊗ₜ[ℝ] y)))
  have he : (b.coord j).comp (F.action (R.cartanSlice 𝔱 y)).toLinearMap = a j • b.coord j := by
    apply b.ext
    intro k
    by_cases h : k = j <;> simp [hwt, h, Module.Basis.coord_apply, a]
  have hc := congrArg F.action (R.slice_commute hfix y).eq
  rw [map_mul, map_mul] at hc
  have hz : F.action (R.cartanSlice 𝔱 y) (F.action g (b i)) = a i • F.action g (b i) := by
    rw [← mul_apply_eq_comp, ← hc, mul_apply_eq_comp, hwt, map_smul]
    rfl
  apply mul_right_cancel₀ hn
  have ht := LinearMap.congr_fun he (F.action g (b i))
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hz, map_smul,
    LinearMap.smul_apply, smul_eq_mul] using ht.symm

omit [FiniteDimensional ℂ F.Space] in
include hwt in
/-- On each line selected by the wall shift, inverse action and direct action
have reciprocal diagonal coefficients. -/
theorem sliceDiagonal_inv_mul {g : G} (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {Λ₀ Λ₁ : H →ₗ[ℂ] ℂ} (h : IsUniqueWallShift W Λ₀ Λ₁ wts)
    (s : W) (i : K) (hi : s.val Λ₁ + wts i = s.val Λ₀) :
    sliceDiagonal F b g⁻¹ i * sliceDiagonal F b g i = 1 := by
  classical
  have hv : F.action g (b i) = sliceDiagonal F b g i • b i := by
    rw [← b.sum_repr (F.action g (b i)), Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      have hz : b.coord j (F.action g (b i)) = 0 := by
        by_contra hn
        exact hj (h.eq_of_weight_eq W Λ₀ Λ₁ wts hi (R.weight_eq_of_coord_ne_zero wts b hwt hfix hn))
      rw [← Module.Basis.coord_apply, hz, zero_smul]
    · simp
  have hc : F.action g⁻¹ (F.action g (b i)) = b i := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hv, map_smul] at hc
  rw [mul_comm]
  simpa [sliceDiagonal, Module.Basis.coord_apply] using congrArg (b.coord i) hc

end Langlands.RealReductive.RealReductiveGroup
