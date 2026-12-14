import Langlands.Representation.RealReductive.CartanSliceRhoCover
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # Alternating Weyl numerators on translated Cartan slices -/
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

variable (hI : R.IsInnerType) (ht : R.IsThetaStableCartan 𝔱)
local notation "P" => R.cartanSlicePositiveRoots B
local notation "hP" => R.isCartanPositiveSystem_slice B ht
local notation "W" => R.cartanWeylGroup 𝔱
local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔱 : Set R.zeroGroup)

/-- The transported differential for a Cartan Weyl element. -/
def sliceWeylRate (lam : 𝔱 →ₗ[ℝ] ℂ) (w : W) : 𝔱 →ₗ[ℝ] ℂ :=
  R.normalizerTransport hI ht w.out lam

/-- The signed coefficient of a translated character on the slice, including
the inverse of the base lift's second coordinate. -/
def sliceWeylCoefficient (η : R.rhoCover 𝔱 P →* ℂˣ) (c : ℂ) (q : R.rhoCover 𝔱 P) (w : W) : ℂ :=
  let n : N := w.out
  let Q := (P).image (R.normalizerTransport hI ht n)
  (q.val.2 : ℂ)⁻¹ * c * R.imaginarySignature 𝔱 P Q * (η (rhoCoverWeylHom hI ht hP n q) : ℂ)

variable (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
  (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)

include hR in
set_option maxHeartbeats 2400000 in
/-- The slice expansion at a lift of an arbitrary base point holds on every
regular translate, including on components disjoint from the identity. -/
theorem cartanSliceNumerator_of_weylAlternatingExpansion [Fintype W]
    {Θ : R.zeroGroup → ℂ} {η : R.rhoCover 𝔱 P →* ℂˣ} {c : ℂ} {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hη : R.IsRhoCoverDifferential 𝔱 P η lam) (hf : R.IsWeylAlternatingExpansion 𝔱 P Θ η c)
    (q : R.rhoCover 𝔱 P) (y : 𝔱) (hy : R.IsRegular ((q.val.1 : G) * R.cartanSlice 𝔱 y)) :
    R.cartanSliceDenominator B C q.val.1 y *
        (Θ ∘ (R.fullSliceEquiv h₀).symm) ((q.val.1 : G) * R.cartanSlice 𝔱 y) =
      ∑ w : W, R.sliceWeylCoefficient B hI ht η c q w *
        Complex.exp (R.sliceWeylRate hI ht lam w y) := by
  obtain ⟨Y,rfl⟩ := exists_cartanZeroToCartan_eq (R := R) (Y := y)
    ((R.mem_lieZeroGroup_iff_exp _).mpr (h₀.ge trivial))
  let x := q * R.rhoCoverExp hR ht hP Y
  have hx := R.coe_rhoCover_slice B hR ht q Y
  have hx' : R.IsRegular (x.val.1 : G) := hx.symm ▸ hy
  have hreg : x ∈ R.rhoCoverRegularSet 𝔱 P := fun α ha =>
    R.cartanRootCharacter_ne_one_at_regular ht (((hP).1 α).mpr (.inl ha)) _ hx'
  obtain ⟨F, ε, hF, hsum⟩ := hf
  have he := hsum x hreg
  rw [R.weylDenominator_rhoCover_slice B C hR ht q Y, mul_assoc,
    finsum_eq_sum_of_fintype] at he
  have hv : (R.fullSliceEquiv h₀).symm (x.val.1 : G) = x.val.1.val :=
    (R.fullSliceEquiv h₀).symm_apply_apply x.val.1.val
  rw [Function.comp_apply, ← hx, hv, ← inv_mul_cancel_left₀ (Units.ne_zero q.val.2)
    (R.cartanSliceDenominator B C q.val.1 (R.cartanZeroToCartan 𝔱 Y) * Θ x.val.1.val),
    he, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let n : N := w.out
  let Q := (P).image (R.normalizerTransport hI ht n)
  have hQ := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI ht n P Q).2 rfl
  have hn := hF n Q hQ
  rw [show (QuotientGroup.mk n : W) = w from Quotient.out_eq' w] at hn
  have hd := isRhoCoverDifferential_comp_rhoCoverWeylHom hI ht n hP hR hη
  have hexp := (isRhoCoverDifferential_iff_apply_rhoCoverExp ht hP hR).mp hd Y
  rw [hn.1, hn.2, rhoCoverWeylTranslate_eq hI ht hP n hQ]
  change _ * (c * (_ * ((η.comp (rhoCoverWeylHom hI ht hP n))
    (q * R.rhoCoverExp hR ht hP Y) : ℂ))) = _
  rw [map_mul, Units.val_mul, hexp]
  simp only [sliceWeylCoefficient, sliceWeylRate, MonoidHom.comp_apply, n, Q, mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
