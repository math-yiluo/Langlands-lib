import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticAngular
import Langlands.Endoscopy.EllipticSL2.RealCircle

/-! # Recovering the real χ-datum from a comparison on the torus -/

noncomputable section
open Langlands.Global
open scoped Topology

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

section Local
variable (e : ℝ) [Fact (¬ IsSquare e)]

theorem realChi_norm (y : (Extension e)ˣ) : ‖(realChi e y : ℂ)‖ = 1 := by
  let z := complexCoordinates e y.val
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff (complexCoordinates e) (complexCoordinates e).injective).mpr y.ne_zero)
  change ‖z / (‖z‖ : ℂ)‖ = 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']

/-- The polar projection sends a nonzero complex number to its unit direction. -/
def realPolar : (Extension e)ˣ →ₜ* Torus e where
  toFun y := ⟨Units.map (complexCoordinates e).symm.toMonoidHom (realChi e y), by
    apply Units.ext
    change Algebra.norm ℝ ((complexCoordinates e).symm (realChi e y : ℂ)) = 1
    rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, realChi_norm, one_pow]⟩
  map_one' := Subtype.ext (map_one ((Units.map (complexCoordinates e).symm.toMonoidHom).comp
    (realChi e).toMonoidHom))
  map_mul' x y := Subtype.ext (map_mul ((Units.map (complexCoordinates e).symm.toMonoidHom).comp
    (realChi e).toMonoidHom) x y)
  continuous_toFun := by
    have hc : Continuous (complexCoordinates e).symm :=
      IsModuleTopology.continuous_of_linearMap (complexCoordinates e).symm.toLinearMap
    rw [(torus_val_isClosedEmbedding e).isInducing.continuous_iff]
    exact (hc.units_map _).comp (realChi e).continuous

theorem realPolar_val (y : (Extension e)ˣ) :
    complexCoordinates e (realPolar e y).val.val = (realChi e y : ℂ) :=
  (complexCoordinates e).apply_symm_apply _

theorem realPolar_torus (z : Torus e) : realPolar e z.val = z := by
  apply Subtype.ext
  apply Units.ext
  apply (complexCoordinates e).injective
  rw [realPolar_val]
  change complexCoordinates e z.val.val / (‖complexCoordinates e z.val.val‖ : ℂ) = _
  rw [← realTorusCircle_apply e z (), Circle.norm_coe, Complex.ofReal_one, div_one]

theorem realPolar_positive (t : ℝˣ) (ht : 0 < t.val) : realPolar e (scalarUnits e t) = 1 := by
  apply Subtype.ext
  apply Units.ext
  apply (complexCoordinates e).injective
  rw [realPolar_val, show (realChi e (scalarUnits e t) : ℂ) = _ from realChi_isChi e t,
    (localStatement.2.1 e).2, ite_eq_left ht]
  exact (map_one (complexCoordinates e)).symm

theorem realChi_realPolar (y : (Extension e)ˣ) :
    realChi e (realPolar e y).val = realChi e y := by
  apply Units.ext
  exact (realPolar_val e _).symm.trans (by rw [realPolar_torus, realPolar_val])

variable (θ : Torus e →ₜ* ℂˣ)

/-- Pull the inverse torus character back along the polar projection. -/
def polarCharacter : (Extension e)ˣ →ₜ* ℂˣ := (θ.comp (realPolar e))⁻¹

theorem polarCharacter_restrict :
    continuousInverseRestriction (polarCharacter e θ) = θ := by
  apply ContinuousMonoidHom.ext
  intro z
  change ((θ (realPolar e z.val))⁻¹)⁻¹ = θ z
  rw [realPolar_torus, inv_inv]

theorem polarCharacter_iff (ρ : (Extension e)ˣ →* ℂˣ) :
    ρ = (polarCharacter e θ).toMonoidHom ↔
      (∀ t : ℝˣ, 0 < t.val → ρ (scalarUnits e t) = 1) ∧ θ.toMonoidHom = inverseRestriction ρ := by
  constructor
  · rintro rfl
    refine ⟨fun t ht => ?_, congrArg ContinuousMonoidHom.toMonoidHom
      (polarCharacter_restrict e θ).symm⟩
    change (θ (realPolar e (scalarUnits e t)))⁻¹ = 1
    rw [realPolar_positive e t ht, map_one, inv_one]
  · rintro ⟨hp, he⟩
    apply MonoidHom.ext
    intro y
    let z := complexCoordinates e y.val
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr
      ((map_ne_zero_iff (complexCoordinates e) (complexCoordinates e).injective).mpr y.ne_zero)
    let t := Units.mk0 ‖z‖ hz.ne'
    have hy : (realPolar e y).val * scalarUnits e t = y := by
      apply Units.ext
      apply (complexCoordinates e).injective
      rw [Units.val_mul, map_mul, realPolar_val, scalarUnits_val, AlgEquiv.commutes]
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hz.ne')
    change ρ y = (θ.toMonoidHom (realPolar e y))⁻¹
    rw [he]
    change ρ y = ((ρ (realPolar e y).val)⁻¹)⁻¹
    rw [inv_inv]
    conv_lhs => rw [← hy, map_mul, hp t hz, mul_one]

theorem polarCharacter_isChi_iff :
    IsChi e (polarCharacter e θ).toMonoidHom ↔ θ (torusMinusOne e) = -1 := by
  have he : continuousInverseRestriction (polarCharacter e θ) (torusMinusOne e) =
      θ (torusMinusOne e) := DFunLike.congr_fun (polarCharacter_restrict e θ) _
  rw [← he]
  constructor
  · intro hχ
    have hs : scalarUnits e (-1) = -1 := by
      apply Units.ext
      rw [scalarUnits_val, Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]
    have hm : (polarCharacter e θ).toMonoidHom (-1) = -1 := by
      apply Units.ext
      rw [← hs, hχ, (localStatement.2.1 e).2]
      norm_num
    change ((polarCharacter e θ).toMonoidHom (-1))⁻¹ = -1
    rw [hm]
    simp
  · apply realScalar_isChi
    intro t ht
    change (θ (realPolar e (scalarUnits e t)))⁻¹ = 1
    rw [realPolar_positive e t ht, map_one, inv_one]

theorem polarCharacter_unique (η : (Extension e)ˣ →ₜ* ℂˣ) (hχ : IsChi e η.toMonoidHom) :
    (∀ y, rootParameter η.toMonoidHom y * θ (hilbertMap e y) = 1) ↔
      η = polarCharacter e θ := by
  rw [continuousComparison_iff hχ]
  constructor
  · rintro rfl
    obtain ⟨m, rfl⟩ := ((isChi_iff_oddAngular e η).mp hχ).exists
    apply ContinuousMonoidHom.ext
    intro y
    change realChi e y ^ (2 * m - 1) =
      ((realChi e (realPolar e y).val ^ (2 * m - 1))⁻¹)⁻¹
    rw [realChi_realPolar, inv_inv]
  · rintro rfl
    exact (polarCharacter_restrict e θ).symm

theorem existsUnique_realChi_iff :
    (∃! η : (Extension e)ˣ →ₜ* ℂˣ, IsChi e η.toMonoidHom ∧
      ∀ y, rootParameter η.toMonoidHom y * θ (hilbertMap e y) = 1) ↔
    θ (torusMinusOne e) = -1 := by
  rw [← polarCharacter_isChi_iff]
  constructor
  · rintro ⟨η, ⟨hχ, hθ⟩, _⟩
    rwa [← (polarCharacter_unique e θ η hχ).mp hθ]
  · intro hχ
    exact ⟨_, ⟨hχ, (polarCharacter_unique e θ _ hχ).mpr rfl⟩,
      fun η h => (polarCharacter_unique e θ η h.1).mp h.2⟩

end Local

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (ξ : HeckeCharacter (Extension d)) [Fintype I]
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)

theorem quadraticSampleComparison_polar_iff [Nonempty I] {S : Finset (FinitePlace K)}
    {W : Set (Coordinates S)} (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w)) :
    QuadraticSampleComparison r d ξ W θ ↔
      quadraticReal r d ξ = fun i => (polarCharacter _ (θ i)).toMonoidHom := by
  rw [quadraticSampleComparison_iff r d ξ w hW θ]
  constructor
  · rintro ⟨hp, rfl⟩
    exact funext fun i => (polarCharacter_iff _ _ _).mpr ⟨hp i, rfl⟩
  · intro h
    have hh (i : I) := (polarCharacter_iff _ (θ i) _).mp (congrFun h i)
    refine ⟨fun i => (hh i).1, funext fun i => ?_⟩
    exact DFunLike.ext _ _ fun z => DFunLike.congr_fun (hh i).2 z

theorem exists_quadraticTorus_iff [NumberField.IsTotallyReal K] (hr : Function.Surjective r) :
    (∃ ψ : HeckeCharacter (Extension d),
      (∀ i, IsChi (radicands r d i) (quadraticReal r d ψ i)) ∧
      θ = quadraticTorus r d ψ ∧
      ∀ y : (Extension d)ˣ, (∏ᶠ v, quadraticFinite d ψ y v) ^ 2 =
        ∏ i, θ i (atReal r (hilbertMap d y) i)) ↔
    ∀ i, θ i (torusMinusOne _) = -1 := by
  constructor
  · rintro ⟨ψ, hχ, rfl, _⟩
    exact quadraticTorus_minusOne r d ψ hχ
  · intro hs
    let η := fun i => polarCharacter _ (θ i)
    have hχ (i : I) : IsChi (radicands r d i) (η i).toMonoidHom :=
      (polarCharacter_isChi_iff _ _).mpr (hs i)
    obtain ⟨ψ, he, _, hy⟩ := exists_quadraticChi_finite r d η hχ hr
    refine ⟨ψ, by rw [he]; exact hχ, ?_, ?_⟩
    · funext i
      apply DFunLike.ext
      intro z
      change θ i z = (quadraticReal r d ψ i z.val)⁻¹
      rw [he]
      exact DFunLike.congr_fun (polarCharacter_restrict _ (θ i)).symm z
    · intro y
      rw [hy]
      exact Finset.prod_congr rfl fun i _ =>
        DFunLike.congr_fun (polarCharacter_restrict _ (θ i)) _

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
