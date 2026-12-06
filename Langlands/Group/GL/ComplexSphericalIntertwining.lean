import Langlands.Group.GL.PositiveIntertwiningSpherical
import Mathlib.MeasureTheory.Integral.Prod
import Langlands.Representation.Unitary.CentralUnitarizer

/-! # Complex spherical functions and intertwining integrals -/

noncomputable section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace Langlands.GeneralLinear.ComplexSpherical

open Iwasawa
open PositiveSpherical (iwasawaExponent iwasawaExponent_mul_integral
  iwasawaExponent_unipotent_mul iwasawaExponent_torus_mul iwasawaExponent_one
  maximalCompact isOpen_maximalCompact isUniformizingElement_of_ord_eq_one)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

/-- Complex-valued multiplicative characters of the integral exponent lattice. -/
abbrev ExponentCharacter (m : ℕ) := Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

/-- Taking the absolute value of a complex exponent character. -/
abbrev normCharacter (χ : ExponentCharacter m) : PositiveSpherical.ExponentCharacter m :=
  Langlands.PositiveCharacter.normCharacter χ

/-- The complex spherical function `u ϖ^λ k ↦ χ(λ)`. -/
def spherical (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) : ℂ :=
  χ (Multiplicative.ofAdd (iwasawaExponent hπ g))

@[simp]
theorem enorm_spherical (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) :
    ‖spherical hπ χ g‖ₑ = PositiveSpherical.spherical hπ (normCharacter χ) g := rfl

theorem spherical_mul_integral (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F)
    {k : GeneralLinear (m + 1) F} (hk : k ∈ maximalCompact F m) :
    spherical hπ χ (g * k) = spherical hπ χ g := by
  rw [spherical, spherical, iwasawaExponent_mul_integral hπ g hk]

theorem spherical_unipotent_mul (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F) :
    spherical hπ χ (u * g) = spherical hπ χ g := by
  rw [spherical, spherical, iwasawaExponent_unipotent_mul hπ g hu]

theorem spherical_torus_mul (χ : ExponentCharacter m) (lam : Fin (m + 1) → ℤ)
    (g : GeneralLinear (m + 1) F) :
    spherical hπ χ (torus π lam * g) =
      (χ (Multiplicative.ofAdd lam) : ℂ) * spherical hπ χ g := by
  rw [spherical, spherical, iwasawaExponent_torus_mul, ofAdd_add, map_mul, Units.val_mul]

@[simp]
theorem spherical_one (χ : ExponentCharacter m) : spherical hπ χ 1 = 1 := by
  rw [spherical, iwasawaExponent_one, ofAdd_zero, map_one, Units.val_one]

/-- The spherical function is constant on the open cosets `gK` of the maximal compact subgroup. -/
theorem continuous_spherical (χ : ExponentCharacter m) : Continuous (spherical hπ χ) := by
  rw [continuous_iff_continuousAt]
  intro g
  let coset := (fun x => g⁻¹ * x) ⁻¹' (maximalCompact F m : Set (GeneralLinear (m + 1) F))
  have hopen : IsOpen coset :=
    (isOpen_maximalCompact (F := F) m).preimage (continuous_const.mul continuous_id)
  have hmem : g ∈ coset := by
    change g⁻¹ * g ∈ maximalCompact F m
    rw [inv_mul_cancel]
    exact one_mem _
  refine ContinuousAt.congr (f := fun _ => spherical hπ χ g) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with x hx
  have hx' : x = g * (g⁻¹ * x) := by group
  rw [hx', spherical_mul_integral hπ χ g hx]

/-- The Iwasawa covariance rules determine a complex spherical function from its value at one. -/
theorem eq_mul_spherical {χ : ExponentCharacter m} {φ : GeneralLinear (m + 1) F → ℂ}
    (hU : ∀ u ∈ upperUnipotent (m + 1) F, ∀ g, φ (u * g) = φ g)
    (hK : ∀ g, ∀ k ∈ maximalCompact F m, φ (g * k) = φ g)
    (hT : ∀ lam g, φ (torus π lam * g) = (χ (Multiplicative.ofAdd lam) : ℂ) * φ g)
    (g : GeneralLinear (m + 1) F) : φ g = φ 1 * spherical hπ χ g := by
  let hϖ := isUniformizingElement_of_ord_eq_one hπ
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent hϖ g
  have h1 : φ g = φ (torus π (iwasawaExponent hπ g) * 1) := by
    conv_lhs => rw [hg]
    rw [hK _ k hk, hU u hu, mul_one]
  rw [h1, hT, spherical, mul_comm]

/-- The intertwining integrand in the coordinates of the roots of `U ∩ w U⁻ w⁻¹`. -/
abbrev intertwiningIntegrand (w : Equiv.Perm (Fin (m + 1)))
    (Φ : GeneralLinear (m + 1) F → ℂ) (y : GeneralLinear (m + 1) F)
    (X : InversionRoot w → F) : ℂ :=
  Φ ((permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val * y)

theorem continuous_intertwiningIntegrand {w : Equiv.Perm (Fin (m + 1))}
    {Φ : GeneralLinear (m + 1) F → ℂ} (hΦ : Continuous Φ) (y : GeneralLinear (m + 1) F) :
    Continuous (intertwiningIntegrand w Φ y) :=
  hΦ.comp ((continuous_const.mul
    (continuous_subtype_val.comp (inversionCoordinates w).symm.continuous)).mul continuous_const)

variable [MeasurableSpace F] [BorelSpace F]

/-- The complex intertwining integral with the product of the additive coordinate measures. -/
def intertwining (μF : Measure F) (w : Equiv.Perm (Fin (m + 1)))
    (Φ : GeneralLinear (m + 1) F → ℂ) (y : GeneralLinear (m + 1) F) : ℂ :=
  ∫ X, intertwiningIntegrand w Φ y X ∂Measure.pi (fun _ : InversionRoot w => μF)

/-- Absolute convergence follows from the positive spherical integral for the norm character. -/
theorem integrable_intertwining_spherical (μF : Measure F) [μF.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin (m + 1))) {χ : ExponentCharacter m}
    (hχ : PositiveSpherical.RootCondition F w (normCharacter χ))
    (y : GeneralLinear (m + 1) F) :
    Integrable (intertwiningIntegrand w (spherical hπ χ) y)
      (Measure.pi fun _ : InversionRoot w => μF) := by
  refine ⟨(continuous_intertwiningIntegrand (continuous_spherical hπ χ) y).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact PositiveSpherical.intertwining_spherical_lt_top hπ μF w hχ y

omit [BorelSpace F] in
theorem intertwining_const_mul (μF : Measure F) (w : Equiv.Perm (Fin (m + 1))) (a : ℂ)
    (Φ : GeneralLinear (m + 1) F → ℂ) (y : GeneralLinear (m + 1) F) :
    intertwining μF w (fun g => a * Φ g) y = a * intertwining μF w Φ y :=
  integral_const_mul a _

/-- For a length-additive product the intertwining integrals compose when the integral
in the combined inversion coordinates is absolutely convergent. -/
theorem intertwining_mul (μF : Measure F) [SigmaFinite μF] [μF.IsAddLeftInvariant]
    {w₁ w₂ : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    {Φ : GeneralLinear (m + 1) F → ℂ} (y : GeneralLinear (m + 1) F)
    (hInt : Integrable (intertwiningIntegrand (w₁ * w₂) Φ y)
      (Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF)) :
    intertwining μF (w₁ * w₂) Φ y = intertwining μF w₁ (intertwining μF w₂ Φ) y := by
  have hp := inversionProduct_measurePreserving (F := F) h μF
  have hmap := hInt.aestronglyMeasurable
  rw [← hp.map_eq] at hmap
  have hFubini := integral_prod_symm _ (hp.integrable_comp_of_integrable hInt)
  simp only [Function.comp_def] at hFubini
  conv_lhs => rw [intertwining, ← hp.map_eq, integral_map hp.measurable.aemeasurable hmap, hFubini]
  conv_rhs => simp only [intertwining, intertwiningIntegrand]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X₁ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun X₂ => ?_)
  dsimp only [intertwiningIntegrand]
  congr 1
  simp only [Homeomorph.symm_apply_apply, inversionProduct_val, map_mul]
  group

theorem intertwining_one (μF : Measure F) [SigmaFinite μF] (Φ : GeneralLinear (m + 1) F → ℂ)
    (y : GeneralLinear (m + 1) F) : intertwining μF 1 Φ y = Φ y := by
  rw [intertwining, Measure.pi_of_empty (x := isEmptyElim), integral_dirac]
  simp only [intertwiningIntegrand, PositiveSpherical.inversionCoordinates_symm_one,
    map_one, inv_one, one_mul]

omit [BorelSpace F] in
/-- For an adjacent transposition the inversion-coordinate integral has one additive variable. -/
theorem intertwining_simpleReflection (μF : Measure F)
    {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
    (Φ : GeneralLinear (m + 1) F → ℂ) (y : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') Φ y =
      ∫ c, Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c * y) ∂μF := by
  have hp : MeasurePreserving
      (@MeasurableEquiv.funUnique _ F (PositiveSpherical.simpleRootUnique hk) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection k k') => μF) μF := by
    let _ := PositiveSpherical.simpleRootUnique hk
    convert measurePreserving_funUnique μF (InversionRoot (simpleReflection k k'))
  let G (c : F) := Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
    PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c * y)
  change _ = ∫ c, G c ∂μF
  rw [intertwining, ← hp.integral_comp' G]
  simp only [intertwiningIntegrand, PositiveSpherical.inversionCoordinates_symm_simpleReflection hk]
  rfl

end Langlands.GeneralLinear.ComplexSpherical
