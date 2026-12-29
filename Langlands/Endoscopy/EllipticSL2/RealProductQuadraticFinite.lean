import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticCM
import Langlands.Global.Factors.HeckeFiniteRamification

/-! # The finite product for a totally imaginary quadratic extension of a totally real field -/

noncomputable section
open Langlands.Global Langlands.Global.HeckeFunctionalEquation
open scoped Topology

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]

section Places

variable [NumberField.IsTotallyReal K] (hr : Function.Surjective r)

open NumberField.InfinitePlace in
include hr in
private theorem count_quadraticPlaces [Fintype I] :
    nrRealPlaces (Extension d) = 0 ∧ nrComplexPlaces (Extension d) = Fintype.card I := by
  classical
  have hn : Fintype.card I = Module.finrank ℚ K := by
    rw [NumberField.IsTotallyReal.finrank]
    exact Fintype.card_congr (Equiv.ofBijective r ⟨r.injective, hr⟩)
  let f : I → {v : InfinitePlace (Extension d) // v.IsComplex} := fun i =>
    ⟨quadraticPlace r d i, quadraticPlace_isComplex r d i⟩
  have hi : Fintype.card I ≤ nrComplexPlaces (Extension d) :=
    Fintype.card_le_of_injective f fun i j h => quadraticPlace_injective r d (congrArg Subtype.val h)
  have hc := card_add_two_mul_card_eq_rank (Extension d)
  rw [← Module.finrank_mul_finrank ℚ K (Extension d),
    Algebra.IsQuadraticExtension.finrank_eq_two K (Extension d), ← hn] at hc
  omega

include hr in
theorem quadraticCM : NumberField.IsCMField (Extension d) := by
  classical
  let _ := Fintype.ofInjective r r.injective
  have : NumberField.IsTotallyComplex (Extension d) :=
    NumberField.nrRealPlaces_eq_zero_iff.mp (count_quadraticPlaces r d hr).1
  exact NumberField.IsCMField.ofCMExtension K (Extension d)

include hr in
theorem quadraticPlace_bijective : Function.Bijective (quadraticPlace r d) := by
  classical
  let _ := Fintype.ofInjective r r.injective
  obtain ⟨h₁,h₂⟩ := count_quadraticPlaces r d hr
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨quadraticPlace_injective r d, ?_⟩
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h₁, h₂, zero_add]

end Places

section Finite

variable (ξ : HeckeCharacter (Extension d)) (x : (Extension d)ˣ)

/-- The component at a finite place of the quadratic field evaluated on a principal idele. -/
def quadraticFinite (v : FinitePlace (Extension d)) : ℂˣ :=
  ξ.finiteComponent v (finiteIdeleProjection _ v (diagonalUnits _ x))

theorem quadraticFinite_eq_one (v : FinitePlace (Extension d))
    (hu : ξ.IsUnramifiedAt v) (hx : v ∉ nonunitPlaces (diagonalUnits _ x)) :
    quadraticFinite d ξ x v = 1 := by
  apply hu
  let y := integralUnitAt (diagonalUnits _ x) v hx
  exact ⟨y.val.property, y.inv.property⟩

theorem quadraticFinite_prod (T : Finset (FinitePlace (Extension d)))
    (hu : ∀ v ∉ T, ξ.IsUnramifiedAt v)
    (hx : nonunitPlaces (diagonalUnits _ x) ⊆ T) :
    (∏ᶠ v, quadraticFinite d ξ x v) = ∏ v ∈ T, quadraticFinite d ξ x v := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  exact hv (quadraticFinite_eq_one d ξ x v (hu v h) (mt (@hx v) h))

theorem quadraticFinite_full_product :
    (∏ v, quadraticInfinity d ξ x v) * (∏ᶠ v, quadraticFinite d ξ x v) = 1 := by
  classical
  obtain ⟨B, hB⟩ := exists_finset_isUnramifiedAt (Extension d) ξ
  let T := (multiplicativeIntegralControl ξ ∪ B) ∪ nonunitPlaces (diagonalUnits _ x)
  rw [quadraticFinite_prod d ξ x T (fun v hv => hB v
    (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h)))) Finset.subset_union_right]
  exact diagonal_multiplicative_product ξ x T
    (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right

variable [NumberField.IsTotallyReal K] [Fintype I] (hr : Function.Surjective r)

include hr in
theorem quadraticComplement_eq_finite :
    quadraticComplement r d ξ x = ∏ᶠ v, quadraticFinite d ξ x v := by
  classical
  have he : (∏ i, quadraticReal r d ξ i (extendUnit (embedding r i) d x)) =
      ∏ v, quadraticInfinity d ξ x v := by
    simp only [quadraticReal_apply]
    exact Fintype.prod_equiv (Equiv.ofBijective _ (quadraticPlace_bijective r d hr))
      _ _ (fun _ => rfl)
  rw [quadraticComplement_eq, he]
  exact (eq_inv_of_mul_eq_one_right (quadraticFinite_full_product d ξ x)).symm

include hr in
theorem exists_quadraticFinite_comparison (m : I → ℤ) :
    ∃ ψ : HeckeCharacter (Extension d),
      (∀ i, quadraticReal r d ψ i = (oddAngular (radicands r d i) (m i)).toMonoidHom) ∧
      (∀ y : (Extension d)ˣ, (∏ᶠ v, quadraticFinite d ψ y v) ^ 2 =
        ∏ i, oddTorus r d m i (atReal r (hilbertMap d y) i)) ∧
      (∀ y : (Extension d)ˣ, (∏ᶠ v, quadraticFinite d ψ y v) *
        character (quadraticReal r d ψ) (principalPairs r y) = 1) := by
  have : NumberField.IsCMField (Extension d) := quadraticCM r d hr
  obtain ⟨ψ, hψ⟩ := exists_quadraticOddAngular r d m
  refine ⟨ψ, hψ.2.2, fun y => ?_, fun y => ?_⟩
  · rw [← quadraticComplement_eq_finite r d ψ y hr]
    exact hψ.square y
  · rw [← quadraticComplement_eq_finite r d ψ y hr]
    exact quadratic_product r d ψ y

end Finite

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
