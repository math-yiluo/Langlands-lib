import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticHecke
import Langlands.Endoscopy.EllipticSL2.ComparisonCharacter

/-! # Descent of complementary Hecke products to the norm-one torus -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] (ξ : HeckeCharacter (Extension d))
  [Fintype I] {S : Finset (FinitePlace K)}

theorem quadraticComplement_eq (x : (Extension d)ˣ) :
    quadraticComplement r d ξ x =
      (∏ i, quadraticReal r d ξ i (extendUnit (embedding r i) d x))⁻¹ := by
  have he : character (quadraticReal r d ξ) (principalPairs r x) =
      ∏ i, quadraticReal r d ξ i (extendUnit (embedding r i) d x) := by
    change (∏ i, auxiliaryMu (quadraticReal r d ξ i)
      (localStatement.2.1 _).1 (principalPairs r x i)) = _
    exact Finset.prod_congr rfl fun i _ =>
      auxiliaryMu_section (quadraticReal r d ξ i) (localStatement.2.1 _).1 _
  rw [← he]
  exact eq_inv_of_mul_eq_one_left (quadratic_product r d ξ x)

theorem quadraticComplement_mul (x y : (Extension d)ˣ) :
    quadraticComplement r d ξ (x * y) =
      quadraticComplement r d ξ x * quadraticComplement r d ξ y := by
  simp only [quadraticComplement_eq, map_mul]
  rw [← mul_inv, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => map_mul (quadraticReal r d ξ i) _ _

/-- Joint restriction of the selected local characters to real scalars. -/
def quadraticScalarProduct (t : I → ℝˣ) : ℂˣ :=
  ∏ i, quadraticReal r d ξ i (scalarUnits _ (t i))

theorem quadraticComplement_scalar (a : Kˣ) :
    quadraticComplement r d ξ (scalarUnits d a) =
      (quadraticScalarProduct r d ξ (realScalars r a))⁻¹ := by
  rw [quadraticComplement_eq]
  simp only [extendUnit_scalar]
  rfl

theorem continuous_quadraticScalarProduct : Continuous (quadraticScalarProduct r d ξ) := by
  apply continuous_finsetProd
  intro i _
  exact ((auxiliaryCharacter_smooth_iff _).mp (smoothQuadraticReal r d ξ i)).comp
    ((scalarUnits_isClosedEmbedding _).continuous.comp (continuous_apply i))

theorem quadraticComplement_window_iff [Nonempty I] {b : Scalars S}
    {W : Set (Scalars S)} (hW : W ∈ 𝓝 b) :
    (∀ a : Kˣ, finiteScalars S a ∈ W → quadraticComplement r d ξ (scalarUnits d a) = 1) ↔
      ∀ i (t : ℝˣ), quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
  classical
  constructor
  · intro h i t
    have he : quadraticScalarProduct r d ξ = fun _ => 1 := by
      apply (dense_realScalars r hW).equalizer
        (continuous_quadraticScalarProduct r d ξ) continuous_const
      funext a
      have ha := h a.val a.property
      rwa [quadraticComplement_scalar, inv_eq_one] at ha
    let u : I → ℝˣ := fun j => if j = i then t else 1
    have hu := congrFun he u
    unfold quadraticScalarProduct at hu
    rw [Finset.prod_eq_single i] at hu
    · simpa [u] using hu
    · intro j _ hji
      simp [u, hji]
    · simp
  · intro h a _
    rw [quadraticComplement_scalar, inv_eq_one]
    exact Finset.prod_eq_one fun i _ => h i _

theorem quadraticComplement_scalar_iff [Nonempty I] :
    (∀ a : Kˣ, quadraticComplement r d ξ (scalarUnits d a) = 1) ↔
      ∀ i (t : ℝˣ), quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
  simpa using quadraticComplement_window_iff r d ξ
    (S := ∅) (b := 0) (W := Set.univ) Filter.univ_mem

theorem quadraticComplement_fibre_iff [Nonempty I] (x : (Extension d)ˣ) :
    (∀ y, hilbertMap d y = hilbertMap d x →
      quadraticComplement r d ξ y = quadraticComplement r d ξ x) ↔
      ∀ i (t : ℝˣ), quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
  rw [← quadraticComplement_scalar_iff]
  constructor
  · intro h a
    have he := h (x * scalarUnits d a) (by rw [map_mul, hilbertMap_scalarUnits, mul_one])
    rwa [quadraticComplement_mul, mul_eq_left] at he
  · intro h y hy
    obtain ⟨a, ha⟩ := (hilbertMap_eq_one_iff (y / x)).mp (by rw [map_div, div_eq_one]; exact hy)
    rw [← div_mul_cancel y x, ← ha, quadraticComplement_mul, h, one_mul]

omit [Fintype I] in
theorem quadraticReal_descent_iff (i : I) :
    (∀ t : ℝˣ, quadraticReal r d ξ i (scalarUnits _ t) = 1) ↔
      ∃! θ : Torus (radicands r d i) →ₜ* ℂˣ,
        ∀ y, θ (hilbertMap _ y) = quadraticReal r d ξ i y := by
  constructor
  · intro h
    let e := radicands r d i
    let η : (Extension e)ˣ →ₜ* ℂˣ :=
      ⟨quadraticReal r d ξ i, (auxiliaryCharacter_smooth_iff _).mp (smoothQuadraticReal r d ξ i)⟩
    obtain ⟨θ, hθ⟩ := (auxiliaryDual_bijective (1 : (Extension e)ˣ →ₜ* ℂˣ)).surjective
      ⟨η, fun t => by change quadraticReal r d ξ i (scalarUnits _ t) = (1 : ℂˣ)⁻¹
                      rw [h, inv_one]⟩
    have hp (y : (Extension e)ˣ) : θ (hilbertMap e y) = quadraticReal r d ξ i y := by
      have he := DFunLike.congr_fun (congrArg Subtype.val hθ) y
      change θ (hilbertMap e y) / 1 = quadraticReal r d ξ i y at he
      rwa [div_one] at he
    refine ⟨θ, hp, fun θ' h' => ?_⟩
    apply DFunLike.ext
    intro z
    obtain ⟨y, rfl⟩ := hilbertMap_surjective z
    exact (h' y).trans (hp y).symm
  · rintro ⟨θ, hθ, _⟩ t
    rw [← hθ, hilbertMap_scalarUnits, map_one]

theorem quadraticComplement_descent_iff [Nonempty I] (x : (Extension d)ˣ) :
    (∀ y, hilbertMap d y = hilbertMap d x →
      quadraticComplement r d ξ y = quadraticComplement r d ξ x) ↔
      ∀ i, ∃! θ : Torus (radicands r d i) →ₜ* ℂˣ,
        ∀ y, θ (hilbertMap _ y) = quadraticReal r d ξ i y := by
  rw [quadraticComplement_fibre_iff]
  exact forall_congr' (quadraticReal_descent_iff r d ξ)

theorem quadraticComplement_of_descent (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)
    (hθ : ∀ i y, θ i (hilbertMap _ y) = quadraticReal r d ξ i y) (x : (Extension d)ˣ) :
    quadraticComplement r d ξ x = (∏ i, θ i (atReal r (hilbertMap d x) i))⁻¹ := by
  rw [quadraticComplement_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (hθ i (extendUnit (embedding r i) d x)).symm.trans ?_
  exact congrArg (θ i) (mapTorus_hilbertMap (embedding r i) x).symm

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
