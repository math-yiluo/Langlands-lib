import Langlands.Endoscopy.Real.ProductRealOccurrence
import Langlands.Representation.RealReductive.EllipticRhoCover
import Langlands.Representation.RealReductive.EllipticCartanWeylAverage
import Langlands.Representation.RealReductive.EllipticCartanRoots
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CartanSubgroupRegular

/-! # From Cartan quotients to Weyl alternants on the rho cover -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "H" => R.cartanSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "B" => R.rhoCover 𝔥 P
local notation "Δ" => R.weylDenominator 𝔥 P
local notation "ε" => cartanWeylSignature hc (And.left ht) (P := P)
local notation "act" => rhoCoverWeylMap hc (And.left ht) hP

/-- A single quotient on the base torus, with the rho shift absorbed into `ψ`. -/
def rootQuotient (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (ψ : H →* ℂˣ) (t : H) : ℂ :=
  (ψ t : ℂ) / ∏ α ∈ P, (1 - ((R.cartanRootCharacter 𝔥 α t)⁻¹ : ℂˣ).val)

/-- The sum of the quotients at the inverse conjugates by the real Weyl group. -/
def weylQuotient (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (ψ : H →* ℂˣ) (t : H) : ℂ :=
  ∑ᶠ w : W, rootQuotient P ψ (R.cartanConj 𝔥 w.out t)

variable (ψ : R.cartanSubgroup 𝔥 →* ℂˣ)
local notation "η" => R.rhoCoverCharacter 𝔥 P ψ

theorem rootQuotient_eq (x : B) : rootQuotient P ψ x.val.1 = (η x : ℂ) / Δ x := by
  rw [rhoCoverCharacter_apply, Units.val_mul, weylDenominator,
    mul_div_mul_left _ _ (Units.ne_zero x.val.2)]
  rfl

include hc ht hP in
theorem rootQuotient_weyl (x : B) (hx : x ∈ R.rhoCoverRegularSet 𝔥 P) (w : W) :
    Δ x * rootQuotient P ψ (R.cartanConj 𝔥 w.out x.val.1) = ε w * (η (act w x) : ℂ) := by
  have hreg := isRegular_of_mem_rhoCoverRegularSet hc ht.1 hP
    (fun _ h => R.finrank_cartanRootSpace_eq_one ht.1 h) hx
  have hd := weylDenominator_ne_zero_of_isRegular hc ht.1 hP x hreg
  have he : ε w * ε w = 1 := by
    unfold cartanWeylSignature imaginarySignature
    rw [← mul_pow]
    simp
  have hn : ε w ≠ 0 := left_ne_zero_of_mul (ne_of_eq_of_ne he one_ne_zero)
  change Δ x * rootQuotient P ψ (act w x).val.1 = _
  rw [rootQuotient_eq, weylDenominator_rhoCoverWeylMap hc ht.1 hP
    (fun _ h => isImaginaryCartanRoot_of_isEllipticCartan ht h)]
  rw [← mul_div_assoc, div_eq_iff (mul_ne_zero hn hd)]
  calc
    _ = (ε w * ε w) * (Δ x * (η (act w x) : ℂ)) := by rw [he, one_mul]
    _ = _ := by ring

include hc ht hP in
theorem weylQuotient_mul (x : B) (hx : x ∈ R.rhoCoverRegularSet 𝔥 P) :
    Δ x * weylQuotient P ψ x.val.1 = ∑ᶠ w : W, ε w * (η (act w x) : ℂ) := by
  let _ : Finite W := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hc) ht.1
  let _ : Fintype W := Fintype.ofFinite W
  rw [weylQuotient, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => rootQuotient_weyl hc ht hP ψ x hx w

include hc ht hP in
/-- On an elliptic Cartan the base formula and the signed rho-cover formula
are equivalent, with the same scalar. -/
theorem quotient_iff_expansion {Θ : R.zeroGroup → ℂ} {c : ℂ} :
    (∀ t : H, R.IsRegular ((t : R.zeroGroup) : G) → Θ t = c * weylQuotient P ψ t) ↔
      R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let hI := connectedRealPointsInnerType A G R hc
  constructor
  · intro h
    refine ⟨fun w x => (η (act w x) : ℂ), ε, ?_, ?_⟩
    · intro n Q hQ
      have he := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI ht.1 n P Q).mp hQ
      refine ⟨(cartanWeylSignature_mk hc ht.1 n).trans
        (congrArg (R.imaginarySignature 𝔥 P) he.symm),funext fun x => ?_⟩
      change (η (act (n : W) x) : ℂ) = _
      rw [rhoCoverWeylMap_mk, rhoCoverWeylTranslate_eq hI ht.1 hP n hQ]
    · intro x hx
      have hr := isRegular_of_mem_rhoCoverRegularSet hc ht.1 hP
        (fun _ hα => R.finrank_cartanRootSpace_eq_one ht.1 hα) hx
      rw [h _ hr, mul_left_comm, weylQuotient_mul hc ht hP ψ x hx]
  · rintro ⟨φ,σ,hφ,he⟩ t ht'
    obtain ⟨x,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 P t
    have hx : x ∈ R.rhoCoverRegularSet 𝔥 P := fun α hα =>
      cartanRootCharacter_ne_one_of_regular hc ht.1 (hP.isCartanRoot hα) _ ht'
    apply mul_left_cancel₀ (weylDenominator_ne_zero_of_isRegular hc ht.1 hP x ht')
    change Δ x * Θ x.val.1.val = Δ x * (c * weylQuotient P ψ x.val.1)
    rw [he x hx, mul_left_comm (Δ x), weylQuotient_mul hc ht hP ψ x hx]
    congr 1
    apply finsum_congr
    intro w
    obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective w
    let Q := P.image (R.normalizerTransport hI ht.1 n)
    have hQ := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI ht.1 n P Q).mpr rfl
    obtain ⟨hs,hf⟩ := hφ n Q hQ
    rw [hs, hf, cartanWeylSignature_mk, rhoCoverWeylMap_mk,
      rhoCoverWeylTranslate_eq hI ht.1 hP n hQ]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
