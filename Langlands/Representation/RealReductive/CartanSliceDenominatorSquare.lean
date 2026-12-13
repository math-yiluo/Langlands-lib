import Langlands.Representation.RealReductive.CartanSliceNormalizedNumerator

/-! # The complex phase of the Cartan slice denominator -/
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _


variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)

variable (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))

variable (b : R.cartanSubgroup 𝔱)
local notation "b₀" => ((b : R.zeroGroup) : G)

/-- The factor multiplying the character in a numerator germ based at `b`. -/
def cartanSliceDenominator (x : 𝔱) : ℂ :=
  Complex.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x) *
    ∏ i : B.NegativeLetterIndex,
      (1 - R.cartanSliceAdjointEigenvalue B (b₀ * R.cartanSlice 𝔱 x) i)

private theorem cartanSliceEigenvalue_exp (ht : R.IsThetaStableCartan 𝔱)
    (x : 𝔱) (i : B.NegativeLetterIndex) :
    R.cartanSliceAdjointEigenvalue B (b₀ * R.cartanSlice 𝔱 x) i =
      (R.cartanRootCharacter 𝔱 (R.cartanSliceWeight B i) b : ℂ) *
        Complex.exp (R.cartanSliceWeight B i x) := by
  rw [R.cartanSliceAdjointEigenvalue_mul_cartanSlice B ht.1
    (R.mem_cartanSubgroup.mp b.property), ← R.cartanSliceAdjointEigenvalue_eq_rootCharacter B ht]
  rfl

theorem continuous_cartanSliceDenominator (ht : R.IsThetaStableCartan 𝔱) :
    Continuous (R.cartanSliceDenominator B C b) := by
  refine (Complex.continuous_exp.comp
    (R.cartanSliceRestrictForm 𝔱 (C.rho X₀)).continuous_of_finiteDimensional).mul ?_
  refine continuous_finsetProd _ fun i _ => continuous_const.sub ?_
  simp_rw [R.cartanSliceEigenvalue_exp B b ht]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (R.cartanSliceWeight B i).continuous_of_finiteDimensional)

private theorem one_sub_sq_mul_exp {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    Complex.exp (-z) * (1 - a * Complex.exp z)^2 =
      -a * ((1 - a * Complex.exp z) * (1 - (a * Complex.exp z)⁻¹)) := by
  rw [Complex.exp_neg, mul_inv]
  have he := Complex.exp_ne_zero z
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- The square of the complex denominator differs from the signed discriminant
by a constant depending on the base point and the negative weights. -/
theorem cartanSliceDenominator_sq (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (x : 𝔱) : (R.cartanSliceDenominator B C b x)^2 =
    (∏ i : B.NegativeLetterIndex, -(R.cartanRootCharacter 𝔱 (R.cartanSliceWeight B i) b : ℂ)) *
      (R.weylDiscriminant (b₀ * R.cartanSlice 𝔱 x) : ℂ) := by
  have hmem : ∀ a : G, a ∈ R.zeroGroup := by rw [h₀]; exact fun a => Subgroup.mem_top a
  let g : R.cartanSubgroup 𝔱 := ⟨⟨b₀ * R.cartanSlice 𝔱 x, hmem _⟩,
    R.mem_cartanSubgroup.mpr (R.adjoint_mul_cartanSlice_fixes ht.1
      (R.mem_cartanSubgroup.mp b.property) x)⟩
  have hw := R.weylDiscriminant_eq_sliceProduct B ht g
  dsimp only [g] at hw
  rw [hw, cartanSliceDenominator, mul_pow, sq (Complex.exp _), ← Complex.exp_add, ← two_mul,
    R.twice_cartanSliceRestrictForm_rho B C ht.1, ← Finset.sum_neg_distrib,
    Complex.exp_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [R.cartanSliceEigenvalue_exp B b ht]
  exact one_sub_sq_mul_exp (Units.ne_zero _) _

private theorem ratio_constant_of_sq {Z : Type*} [TopologicalSpace Z] {U : Set Z}
    (hU : IsConnected U) {f : Z → ℂ} {r D : Z → ℝ} {a : ℂ}
    (hf : ContinuousOn f U) (hr : ContinuousOn r U) (ha : a ≠ 0)
    (hne : ∀ x ∈ U, r x ≠ 0) (he : ∀ x ∈ U, f x ^ 2 = a * (D x : ℂ))
    (hd : ∀ x ∈ U, |D x| = r x ^ 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ U, f x = c * (r x : ℂ) := by
  let q (x : Z) := f x / (r x : ℂ)
  have hn (x) (hx : x ∈ U) : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne x hx)
  have hc : ContinuousOn q U := hf.div (Complex.continuous_ofReal.comp_continuousOn hr) hn
  have hq (x) (hx : x ∈ U) : q x ^ 4 = a ^ 2 := by
    have hd' : (D x : ℂ)^2 = ((r x : ℂ)^2)^2 := by
      exact_mod_cast (sq_abs (D x)).symm.trans (congrArg (fun y : ℝ => y^2) (hd x hx))
    rw [show 4 = 2 * 2 from rfl, pow_mul, show q x = f x / (r x : ℂ) from rfl, div_pow, he x hx,
      div_pow, mul_pow, hd', mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (hn x hx)))]
  let T := Polynomial.nthRootsFinset 4 (a ^ 2)
  have hm : Set.MapsTo q U (T : Set ℂ) := fun x hx =>
    (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) _).mpr (hq x hx)
  obtain ⟨z, hz⟩ := hU.nonempty
  refine ⟨q z, fun h => (pow_ne_zero 2 ha) ?_, fun x hx => ?_⟩
  · rw [← hq z hz, h, zero_pow (by decide : 4 ≠ 0)]
  exact (div_eq_iff (hn x hx)).mp
    (hU.isPreconnected.constant_of_mapsTo T.finite_toSet.isDiscrete hc hm hx hz)

/-- On a connected parameter domain with a continuous nonvanishing real
square root of the absolute discriminant, the complex denominator is a
constant nonzero multiple of this square root. -/
theorem cartanSliceDenominator_eq_const_mul (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) {Z : Type*} [TopologicalSpace Z] {U : Set Z}
    (hU : IsConnected U) {y : Z → 𝔱} {r : Z → ℝ}
    (hy : ContinuousOn y U) (hr : ContinuousOn r U) (hne : ∀ x ∈ U, r x ≠ 0)
    (hd : ∀ x ∈ U, |R.weylDiscriminant (b₀ * R.cartanSlice 𝔱 (y x))| = r x ^ 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ U, R.cartanSliceDenominator B C b (y x) = c * (r x : ℂ) := by
  refine ratio_constant_of_sq hU ((R.continuous_cartanSliceDenominator B C b ht).comp_continuousOn hy)
    hr ?_ hne (fun x _ => R.cartanSliceDenominator_sq B C b h₀ ht (y x)) hd
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => neg_ne_zero.mpr (Units.ne_zero _)

end Langlands.RealReductive.RealReductiveGroup
