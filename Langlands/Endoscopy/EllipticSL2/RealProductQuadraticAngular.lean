import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticFinite
import Langlands.Endoscopy.Real.ProductRealRegular
import Langlands.HarmonicAnalysis.ArchimedeanCharacterParameters

/-! # Continuous real χ-data and odd angular powers -/

noncomputable section
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

section Local

variable (e : ℝ) [Fact (¬ IsSquare e)]

/-- The unit circle in the complex coordinate used to define `realChi`. -/
def angularLift : Circle →* (Extension e)ˣ :=
  (Units.map (complexCoordinates e).symm.toMonoidHom).comp Circle.toUnits

theorem angularLift_val (u : Circle) :
    complexCoordinates e (angularLift e u).val = (u : ℂ) :=
  (complexCoordinates e).apply_symm_apply _

theorem realChi_angularLift (u : Circle) : realChi e (angularLift e u) = Circle.toUnits u := by
  apply Units.ext
  change complexCoordinates e (angularLift e u).val /
    (‖complexCoordinates e (angularLift e u).val‖ : ℂ) = (u : ℂ)
  rw [angularLift_val, Circle.norm_coe, Complex.ofReal_one, div_one]

theorem oddAngular_injective : Function.Injective (oddAngular e) := by
  intro m k he
  have hw : 2 * m - 1 = 2 * k - 1 := by
    apply Real.ProductGlobalization.Cartan.zpow_separate
    intro u
    have h := DFunLike.congr_fun he (angularLift e u)
    change realChi e (angularLift e u) ^ (2 * m - 1) =
      realChi e (angularLift e u) ^ (2 * k - 1) at h
    rw [realChi_angularLift, ← map_zpow, ← map_zpow] at h
    exact Circle.ext (congrArg Units.val h)
  omega

variable (η : (Extension e)ˣ →ₜ* ℂˣ)

theorem isChi_iff_oddAngular :
    IsChi e η.toMonoidHom ↔ ∃! m : ℤ, η = oddAngular e m := by
  constructor
  · intro hχ
    let ρ := inComplexCoordinates (complexCoordinates e) η
    have hc : Continuous Circle.toUnits :=
      Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    obtain ⟨n, hn⟩ := HarmonicAnalysis.exists_zpow_of_continuous_circle_mul
      (fun z => (ρ (Circle.toUnits z) : ℂ)) (Units.continuous_val.comp (ρ.continuous.comp hc))
      (by rw [map_one, map_one, Units.val_one]) (by intro x y; rw [map_mul, map_mul, Units.val_mul])
      (fun z => (ρ _).ne_zero)
    change ∀ u : Circle, (η (angularLift e u) : ℂ) = (u : ℂ) ^ n at hn
    have ho : Odd n := by
      have he : angularLift e (-1) = scalarUnits e (-1) := by
        apply Units.ext
        apply (complexCoordinates e).injective
        rw [angularLift_val, scalarUnits_val, AlgEquiv.commutes, Units.val_neg, Units.val_one,
          map_neg, map_one, Circle.coe_neg, Circle.coe_one]
      have h := hn (-1)
      rw [he, show (η (scalarUnits e (-1)) : ℂ) = _ from hχ (-1),
        (localStatement.2.1 e).2, Units.val_neg, Units.val_one, Circle.coe_neg, Circle.coe_one,
        neg_one_zpow_eq_ite] at h
      apply Int.not_even_iff_odd.mp
      intro heven
      norm_num [heven] at h
    obtain ⟨k, hk⟩ := ho
    suffices h : η = oddAngular e (k + 1) from
      ⟨_, h, fun m hm => oddAngular_injective e (hm.symm.trans h)⟩
    apply ContinuousMonoidHom.ext
    intro y
    let z := complexCoordinates e y.val
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr
      ((map_ne_zero_iff (complexCoordinates e) (complexCoordinates e).injective).mpr y.ne_zero)
    let t := Units.mk0 ‖z‖ hz.ne'
    let u : Circle := ⟨(realChi e y : ℂ), mem_sphere_zero_iff_norm.mpr (by
      change ‖z / (‖z‖ : ℂ)‖ = 1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne'])⟩
    have hy : angularLift e u * scalarUnits e t = y := by
      apply Units.ext
      apply (complexCoordinates e).injective
      rw [Units.val_mul, map_mul, angularLift_val, scalarUnits_val, AlgEquiv.commutes]
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hz.ne')
    have ht : η (scalarUnits e t) = 1 := by
      apply Units.ext
      change (η.toMonoidHom (scalarUnits e t) : ℂ) = _
      rw [hχ, (localStatement.2.1 e).2, ite_eq_left (show 0 < t.val from hz), Units.val_one]
    calc
      η y = η (angularLift e u) := by conv_lhs => rw [← hy, map_mul, ht, mul_one]
      _ = oddAngular e (k + 1) y := by
        apply Units.ext
        change (η (angularLift e u) : ℂ) = ((realChi e y ^ (2 * (k + 1) - 1) : ℂˣ) : ℂ)
        rw [hn, Units.val_zpow_eq_zpow_val, show 2 * (k + 1) - 1 = n by omega]
  · rintro ⟨m, rfl, _⟩
    exact oddAngular_isChi e m

end Local

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (η : ∀ i, (Extension (radicands r d i))ˣ →ₜ* ℂˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (η i).toMonoidHom)
  (P : Finset (FinitePlace (Extension d)))

section CM
variable [NumberField.IsCMField (Extension d)]

include hχ in
theorem exists_quadraticChiRealization
    (hP : Disjoint P (P.map (AdelicFunctoriality.finitePlaceEquiv
      (NumberField.IsCMField.complexConj (Extension d)).toRingEquiv).toEmbedding)) :
    ∃ ξ : HeckeCharacter (Extension d),
      (∀ x, ξ (AdelicFunctoriality.ideleClassComplexConj x) = (ξ x)⁻¹) ∧
      (∀ w ∈ P, ξ.IsUnramifiedAt w) ∧
      quadraticReal r d ξ = fun i => (η i).toMonoidHom := by
  choose m hm using fun i => ((isChi_iff_oddAngular _ (η i)).mp (hχ i)).exists
  obtain ⟨ξ, hc, hu, hξ⟩ := exists_quadraticWeightRealization r d m P hP
  refine ⟨ξ, hc, hu, funext fun i => ?_⟩
  rw [hξ i, hm i]

end CM

variable [NumberField.IsTotallyReal K] [Fintype I] (hr : Function.Surjective r)

include hχ hr in
/-- A single global character compares all principal lifts, with no omitted
infinite factors and with the specified real χ-data. -/
theorem exists_quadraticChi_finite :
    ∃ ξ : HeckeCharacter (Extension d),
      (quadraticReal r d ξ = fun i => (η i).toMonoidHom) ∧
      (∀ y : (Extension d)ˣ, (∏ᶠ v, quadraticFinite d ξ y v) *
        character (fun i => (η i).toMonoidHom) (principalPairs r y) = 1) ∧
      (∀ y : (Extension d)ˣ, (∏ᶠ v, quadraticFinite d ξ y v) ^ 2 =
        ∏ i, continuousInverseRestriction (η i) (atReal r (hilbertMap d y) i)) := by
  have : NumberField.IsCMField (Extension d) := quadraticCM r d hr
  obtain ⟨ξ, _, _, he⟩ := exists_quadraticChiRealization r d η hχ ∅ (by simp)
  have hξ : ∀ i, IsChi (radicands r d i) (quadraticReal r d ξ i) := by
    rw [he]
    exact hχ
  refine ⟨ξ, he, fun y => ?_, fun y => ?_⟩
  · rw [← quadraticComplement_eq_finite r d ξ y hr, ← he]
    exact quadratic_product r d ξ y
  · rw [← quadraticComplement_eq_finite r d ξ y hr, quadraticComplement_sq r d ξ hξ]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (quadraticReal r d ξ i (atReal r (hilbertMap d y) i).val)⁻¹ =
      ((η i).toMonoidHom (atReal r (hilbertMap d y) i).val)⁻¹
    rw [he]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
