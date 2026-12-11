import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.CartanFourierCoefficientStatement
import Langlands.Representation.RealReductive.CartanLeviRoots

/-! # The split direction of the imaginary Cartan cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical
open scoped Langlands.RealReductive

open private imaginaryRoot_eq_zero_of_mem_pSpace from
  Langlands.Representation.RealReductive.CartanLeviRoots

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- Every point of the cover is a compact lift times a lifted split exponential. -/
theorem exists_mul_rhoCoverExp_cartanCompactPart (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    (x : R.rhoCover 𝔥 Φ) :
    ∃ (y : R.rhoCoverCompactPart 𝔥 Φ) (Y : R.cartanZeroLieAlgebra 𝔥),
      (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) ∈ R.pSpace ∧
      x = (y : R.rhoCover 𝔥 Φ) * rhoCoverExpOfRoots hR h𝔥 hΦ Y := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥
  obtain ⟨⟨t, X⟩, hX⟩ := e.surjective x.val.1
  let Z : 𝔥 := ⟨X, X.2.1⟩
  have hZero : (X : R.lieAlgebra) ∈ R.lieZeroGroup := X.2.2.2
  rw [← R.range_zeroLieAlgebraInclusion] at hZero
  obtain ⟨W, hW⟩ := hZero
  have hW' : (W : 𝔸) = ((X : R.lieAlgebra) : 𝔸) := congrArg Subtype.val hW
  let Y : R.cartanZeroLieAlgebra 𝔥 := ⟨Z, ⟨⟨Z, rfl⟩, hW' ▸ W.2⟩⟩
  have hY : R.cartanZeroToCartan 𝔥 Y = Z :=
    R.cartanInclusion_injective 𝔥 (cartanInclusion_cartanZeroToCartan Y)
  let s := rhoCoverExpOfRoots hR h𝔥 hΦ Y
  have hs : (s.val.1 : G) = R.exp X := by
    rw [coe_rhoCoverExpOfRoots_base hR h𝔥 hΦ Y, hY]
  let y := x * s⁻¹
  have hy : (y.val.1 : R.zeroGroup) = (t : R.zeroGroup) := by
    apply Subtype.ext
    change (x.val.1 : G) * (s.val.1 : G)⁻¹ = (t : G)
    rw [← hX, he, hs, mul_inv_cancel_right]
  have hy' : y ∈ R.rhoCoverCompactPart 𝔥 Φ := by
    change (y.val.1 : R.zeroGroup) ∈ R.cartanCompactPart 𝔥
    rw [hy]
    exact t.2
  exact ⟨⟨y, hy'⟩, Y, hY.symm ▸ X.2.2.1, (inv_mul_cancel_right x s).symm⟩

/-- Every imaginary root character is trivial at a split Cartan exponential. -/
theorem cartanRootCharacter_rhoCoverExp_base_eq_one_of_imaginary (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) ∈ R.pSpace) :
    R.cartanRootCharacter 𝔥 α (rhoCoverExpOfRoots hR h𝔥 hΦ Y).val.1 = 1 := by
  apply Units.ext
  change (R.cartanRootCharacter 𝔥 α (R.cartanZeroExpToSubgroup hR h𝔥.1 Y) : ℂ) = 1
  rw [R.cartanRootCharacter_cartanZeroExp hR h𝔥 hα.1,
    imaginaryRoot_eq_zero_of_mem_pSpace h𝔥 hα _ hY, Complex.exp_zero]

/-- Imaginary root characters are trivial along the lifted split exponential,
so both the root factors and the cover coordinate of the denominator are unchanged. -/
theorem weylDenominator_mul_rhoCoverExp_eq_of_imaginary (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : ∀ α ∈ Φ, R.IsImaginaryCartanRoot 𝔥 α)
    (x : R.rhoCover 𝔥 Φ) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) ∈ R.pSpace) :
    R.weylDenominator 𝔥 Φ (x * rhoCoverExpOfRoots hR h𝔥 (fun α hα => (hΦ α hα).1) Y) =
      R.weylDenominator 𝔥 Φ x := by
  let s := rhoCoverExpOfRoots hR h𝔥 (fun α hα => (hΦ α hα).1) Y
  have hα₀ (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ Φ) : α (R.cartanZeroToCartan 𝔥 Y) = 0 :=
    imaginaryRoot_eq_zero_of_mem_pSpace h𝔥 (hΦ α hα) _ hY
  have hsα (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ Φ) : R.cartanRootCharacter 𝔥 α s.val.1 = 1 :=
    cartanRootCharacter_rhoCoverExp_base_eq_one_of_imaginary hR h𝔥 _ (hΦ α hα) Y hY
  have hs₂ : s.val.2 = 1 := by
    apply Units.ext
    change Complex.exp (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 Y)) = 1
    rw [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero hα₀,
      smul_zero, Complex.exp_zero]
  change R.weylDenominator 𝔥 Φ (x * s) = _
  have h₂ : (x * s).val.2 = x.val.2 := by change x.val.2 * s.val.2 = _; rw [hs₂, mul_one]
  have h₁ (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ Φ) :
      R.cartanRootCharacter 𝔥 α (x * s).val.1 = R.cartanRootCharacter 𝔥 α x.val.1 := by
    change R.cartanRootCharacter 𝔥 α (x.val.1 * s.val.1) = _
    rw [map_mul, hsα α hα, mul_one]
  simp only [weylDenominator, h₂]
  congr 1
  exact Finset.prod_congr rfl fun α hα => by rw [h₁ α hα]

end Langlands.RealReductive.RealReductiveGroup
