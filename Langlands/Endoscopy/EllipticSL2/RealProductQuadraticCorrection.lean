import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticPolar

/-! # Determining the unsquared correction on principal lifts -/

noncomputable section
open Langlands.Global
open scoped Topology

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

theorem realPolar_sq (e : ℝ) [Fact (¬ IsSquare e)] (y : (Extension e)ˣ) :
    realPolar e y ^ 2 = hilbertMap e y := by
  let z := complexCoordinates e y.val
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff (complexCoordinates e) (complexCoordinates e).injective).mpr y.ne_zero)
  let t := Units.mk0 ‖z‖ hz.ne'
  have hy : (realPolar e y).val * scalarUnits e t = y := by
    apply Units.ext
    apply (complexCoordinates e).injective
    rw [Units.val_mul, map_mul, realPolar_val, scalarUnits_val, AlgEquiv.commutes]
    exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hz.ne')
  conv_rhs => rw [← hy, map_mul, hilbertMap_scalarUnits, mul_one, hilbertMap_torus]

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K)
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)

/-- The local auxiliary characters determined by the prescribed torus family. -/
def polarFamily (i : I) : (Extension (radicands r d i))ˣ →* ℂˣ :=
  (polarCharacter _ (θ i)).toMonoidHom

theorem polarFamily_smooth :
    ∀ i, (fun y => (polarFamily r d θ i y : ℂ)) ∈ smoothUnits (radicands r d i) :=
  fun i => auxiliaryCharacter_smooth (polarCharacter _ (θ i))

theorem polarFamily_isChi (hs : ∀ i, θ i (torusMinusOne _) = -1) :
    ∀ i, IsChi (radicands r d i) (polarFamily r d θ i) :=
  fun i => (polarCharacter_isChi_iff _ _).mpr (hs i)

theorem polarFamily_parameter (i : I) (y : (Extension (radicands r d i))ˣ) :
    rootParameter (polarFamily r d θ i) y * θ i (hilbertMap _ y) = 1 := by
  change ((θ i (realPolar _ y))⁻¹) ^ 2 * θ i (hilbertMap _ y) = 1
  rw [← realPolar_sq, map_pow, inv_pow, inv_mul_cancel]

variable [Fintype I]

/-- The product of the torus characters evaluated at the directions of a lift. -/
def polarProduct : (Extension d)ˣ →* ℂˣ where
  toFun y := ∏ i, θ i (realPolar _ (extendUnit (embedding r i) d y))
  map_one' := by
    refine Finset.prod_eq_one fun i _ => ?_
    erw [map_one, map_one, map_one]
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    erw [map_mul, map_mul, map_mul]

theorem polarProduct_sq (y : (Extension d)ˣ) :
    polarProduct r d θ y ^ 2 = ∏ i, θ i (atReal r (hilbertMap d y) i) := by
  change (∏ i, θ i (realPolar _ (extendUnit (embedding r i) d y))) ^ 2 = _
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  erw [← map_pow, realPolar_sq (radicands r d i)]
  exact congrArg (θ i) (mapTorus_hilbertMap (embedding r i) y).symm

theorem polarProduct_cancel (y : (Extension d)ˣ) :
    polarProduct r d θ y * character (polarFamily r d θ) (principalPairs r y) = 1 := by
  change (∏ i, θ i (realPolar _ (extendUnit (embedding r i) d y))) *
    (∏ i, auxiliaryMu (polarFamily r d θ i) (localStatement.2.1 _).1 (principalPairs r y i)) = 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  erw [principalPairs, auxiliaryMu_section (polarFamily r d θ i) (localStatement.2.1 _).1]
  exact mul_inv_cancel _

variable [Fact (¬ IsSquare d)] (ξ : HeckeCharacter (Extension d))

theorem quadraticComplement_of_polar (he : quadraticReal r d ξ = polarFamily r d θ) :
    quadraticComplement r d ξ = polarProduct r d θ := by
  funext y
  have h := quadratic_product r d ξ y
  rw [he] at h
  exact mul_right_cancel (h.trans (polarProduct_cancel r d θ y).symm)

theorem quadraticSampleComparison_of_polar {S : Finset (FinitePlace K)}
    (W : Set (Coordinates S)) (he : quadraticComplement r d ξ = polarProduct r d θ) :
    QuadraticSampleComparison r d ξ W θ := by
  intro v x hx
  rw [he, polarProduct_sq, hx]

variable [Nonempty I] {S : Finset (FinitePlace K)}
    {W : Set (Coordinates S)} (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w))

include hW in
theorem quadraticSampleComparison_correction_iff :
    QuadraticSampleComparison r d ξ W θ ↔
      quadraticComplement r d ξ = polarProduct r d θ := by
  refine ⟨fun h => ?_, quadraticSampleComparison_of_polar r d θ ξ W⟩
  exact quadraticComplement_of_polar r d θ ξ
    ((quadraticSampleComparison_polar_iff r d ξ θ w hW).mp h)

include hW in
theorem quadraticSampleComparison_finite_iff [NumberField.IsTotallyReal K]
    (hr : Function.Surjective r) :
    (∀ (v : globalSamples r S d W) (x : (Extension d)ˣ), atReal r (hilbertMap d x) = v.val →
      (∏ᶠ u, quadraticFinite d ξ x u) ^ 2 = ∏ i, θ i (v.val i)) ↔
    ∀ x : (Extension d)ˣ, (∏ᶠ u, quadraticFinite d ξ x u) = polarProduct r d θ x := by
  simpa only [QuadraticSampleComparison, funext_iff,
    quadraticComplement_eq_finite r d ξ _ hr] using
      quadraticSampleComparison_correction_iff r d θ ξ w hW

omit [Nonempty I] in
theorem exists_polarProduct_finite [NumberField.IsTotallyReal K] (hr : Function.Surjective r)
    (hs : ∀ i, θ i (torusMinusOne _) = -1) :
    ∃ ψ : HeckeCharacter (Extension d), quadraticReal r d ψ = polarFamily r d θ ∧
      ∀ x : (Extension d)ˣ, (∏ᶠ u, quadraticFinite d ψ x u) = polarProduct r d θ x := by
  obtain ⟨ψ, he, _, _⟩ := exists_quadraticChi_finite r d
    (fun i => polarCharacter _ (θ i)) (polarFamily_isChi r d θ hs) hr
  refine ⟨ψ, he, fun x => ?_⟩
  rw [← quadraticComplement_eq_finite r d ψ x hr, quadraticComplement_of_polar r d θ ψ he]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
