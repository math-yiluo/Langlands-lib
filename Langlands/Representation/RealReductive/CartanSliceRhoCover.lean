import Langlands.Representation.RealReductive.CartanSliceDenominatorSquare
import Langlands.Representation.RealReductive.RhoCoverWeylDifferential
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint

/-! # The translated Cartan slice on the rho-cover -/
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


open private sliceWeight_injective sliceWeight_positiveSystem from
  Langlands.Representation.RealReductive.CartanSliceDiscriminant
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists

/-- The roots opposite to the weights of the negative letters in the slice basis. -/
def cartanSlicePositiveRoots : Finset (𝔱 →ₗ[ℝ] ℂ) :=
  Finset.univ.image (fun i : B.NegativeLetterIndex => -R.cartanSliceWeight B i)

local notation "P" => R.cartanSlicePositiveRoots B

private theorem sliceRoot_injective : Function.Injective
    (fun i : B.NegativeLetterIndex => -R.cartanSliceWeight B i) :=
  fun _ _ he => sliceWeight_injective R B (neg_injective he)

theorem isCartanPositiveSystem_slice (ht : R.IsThetaStableCartan 𝔱) :
    R.IsCartanPositiveSystem 𝔱 P := by
  let Q := Finset.univ.image (fun i : B.NegativeLetterIndex => R.cartanSliceWeight B i)
  have hQ : R.IsCartanPositiveSystem 𝔱 Q := sliceWeight_positiveSystem R B ht
  have hm (α : 𝔱 →ₗ[ℝ] ℂ) : α ∈ P ↔ -α ∈ Q := by
    simp only [cartanSlicePositiveRoots, Q, Finset.mem_image, Finset.mem_univ, true_and,
      neg_eq_iff_eq_neg]
  refine ⟨fun α => ?_, fun α ha => ?_, fun α ha β hb hs => ?_⟩
  · rw [hm, hm, neg_neg, hQ.1, or_comm]
  · exact fun hn => hQ.2.1 _ ((hm _).mp ha) ((hm _).mp hn)
  · apply (hm _).mpr
    rw [neg_add]
    exact hQ.2.2 _ ((hm _).mp ha) _ ((hm _).mp hb) (neg_add α β ▸ isCartanRoot_neg ht hs)

variable (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))

theorem rhoFunctional_cartanSlicePositiveRoots (ht : R.IsCartanSubalgebra 𝔱) (x : 𝔱) :
    R.rhoFunctional 𝔱 P x = R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [R.twice_cartanSliceRestrictForm_rho B C ht, rhoFunctional, cartanSlicePositiveRoots,
    Finset.sum_image (sliceRoot_injective R B).injOn]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply,
    Finset.sum_neg_distrib, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

variable (hR : R.IsConnectedRealPoints) (ht : R.IsThetaStableCartan 𝔱)
local notation "hP" => R.isCartanPositiveSystem_slice B ht

/-- The base point of a translated lift in ordinary exponential coordinates. -/
theorem coe_rhoCover_slice (q : R.rhoCover 𝔱 P) (Y : R.cartanZeroLieAlgebra 𝔱) :
    ((q * R.rhoCoverExp hR ht hP Y).val.1 : G) =
      (q.val.1 : G) * R.cartanSlice 𝔱 (R.cartanZeroToCartan 𝔱 Y) := by
  exact congrArg ((q.val.1 : G) * ·) (coe_cartanZeroExp Y)

set_option maxHeartbeats 1300000 in
/-- The only extra multiplier on the cover is the second coordinate of the
base lift, even when the base lies on a root wall. -/
theorem weylDenominator_rhoCover_slice (q : R.rhoCover 𝔱 P) (Y : R.cartanZeroLieAlgebra 𝔱) :
    R.weylDenominator 𝔱 P (q * R.rhoCoverExp hR ht hP Y) =
      (q.val.2 : ℂ) * R.cartanSliceDenominator B C q.val.1 (R.cartanZeroToCartan 𝔱 Y) := by
  let g := q * R.rhoCoverExp hR ht hP Y
  let y := R.cartanZeroToCartan 𝔱 Y
  have hz : (g.val.2 : ℂ) = (q.val.2 : ℂ) * Complex.exp (R.rhoFunctional 𝔱 P y) := rfl
  rw [weylDenominator, hz, R.rhoFunctional_cartanSlicePositiveRoots B C ht.1,
    cartanSliceDenominator, ← mul_assoc]
  congr 1
  change (∏ α ∈ Finset.univ.image (fun i : B.NegativeLetterIndex => -R.cartanSliceWeight B i),
    (1 - ((R.cartanRootCharacter 𝔱 α g.val.1)⁻¹ : ℂˣ).val)) = _
  rw [Finset.prod_image (sliceRoot_injective R B).injOn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan ht), inv_inv,
    ← R.cartanSliceAdjointEigenvalue_eq_rootCharacter B ht g.val.1 i]
  exact congrArg (fun z => 1 - R.cartanSliceAdjointEigenvalue B z i)
    (R.coe_rhoCover_slice B hR ht q Y)

end Langlands.RealReductive.RealReductiveGroup
