import Langlands.Representation.RealReductive.CompactCartanSliceCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanSliceRoots

/-! # Central differentiation of an expansion on the compact Cartan -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CompactCartanSliceBasis

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

/-- The compact Cartan denominator at `b` in the negative root basis of the slice. -/
def negativeRootFactorProduct {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (h𝔱 : R.IsCompactCartan 𝔱) (b : R.compactCartanSubgroup 𝔱) : ℂ :=
  ∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue h𝔱 b i)

/-- The right central derivative on the compact Cartan, multiplied by the root denominator,
is the expansion of the numerator with each coefficient weighted by its central character. -/
theorem rightEnvelopingEvaluation_mul_prod_negativeFactors
    (h𝔱 : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X₀ : 𝔱} (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀) (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (b : R.compactCartanSubgroup 𝔱) (hb : R.IsRegular (b : G)) (f : ManifoldTestFunction I G)
    (hf : IsConjugationInvariantNear (f : G → ℂ) (b : G))
    {A : Type*} [Fintype A] (ν : A → 𝔱 →ₗ[ℝ] ℂ) (κ : A → ℂ)
    (hexp : ∀ᶠ y in 𝓝 (0 : 𝔱), (f : G → ℂ) ((b : G) * R.cartanSlice 𝔱 y) =
      ∑ j, geometricExponential ((R.cartanSliceForm 𝔱 (ν j - rho Δ)).comp
        (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B.basis (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => B.adjointEigenvalue h𝔱 b i) (κ j) y)
    (z : R.envelopingCenter) :
    rightEnvelopingEvaluation (b : G) f (R.expChartEnvelopingEquiv z.val) *
        (∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue h𝔱 b i)) =
      ∑ j, R.compactCartanCentralCharacter h𝔱 hΔ (ν j) z * κ j := by
  let : T2Space G := R.t2Space
  let hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1
  let a := B.adjointEigenvalue h𝔱 b
  let Q := B.negativeRootFactorProduct h𝔱 b
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi =>
    (ne_of_lt i.2) (B.realWeight_zero_of_adjointEigenvalue_one h𝔱 b hb i hi.symm)
  have h := rightEnvelopingEvaluation_center_of_cartanExpansion B.basis hC B.isRealRegular
    hC.isLieAbelian (R.cartanSlice 𝔱) (R.contMDiff_cartanSlice 𝔱) (R.cartanSlice_zero 𝔱)
    (R.cartanSlice_add 𝔱 h𝔱.1) (R.cartanSliceEquiv 𝔱).toLinearEquiv
    (R.baseChange_sliceTangent_cartanSlice 𝔱) (b : G) a
    (B.realWeight_zero_of_adjointEigenvalue_one h𝔱 b hb)
    (complexGroupAdjoint_fix_cartanSliceSubalgebra b) (B.complexGroupAdjoint_apply_eigenvector h𝔱 b)
    f hf (fun j => R.cartanSliceForm 𝔱 (ν j - rho Δ)) κ hexp
    (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  change rightEnvelopingEvaluation (b : G) f (R.expChartEnvelopingEquiv z.val) = _ at h
  change _ * Q = _
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (R.cartanSliceVermaCentralCharacter h𝔱 B Δ (ν j) z * _) * Q = _
  rw [R.highestWeightVermaCentralCharacter_cartanSlice h𝔱 hΔ hΔX₀ B]
  have hg : geometricExponential ((R.cartanSliceForm 𝔱 (ν j - rho Δ)).comp
        (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
      (cartanSliceRootForm B.basis (R.cartanSliceEquiv 𝔱).toLinearEquiv)
      (fun i => a i) (κ j) 0 = κ j * Q⁻¹ := by
    simp only [geometricExponential, TensorProduct.tmul_zero, map_zero, Complex.exp_zero, mul_one,
      Finset.prod_inv_distrib, Q, negativeRootFactorProduct, a]
  rw [hg, ← mul_assoc, mul_assoc (_ * _), inv_mul_cancel₀ hQ, mul_one]

end Langlands.RealReductive.RealReductiveGroup.CompactCartanSliceBasis
