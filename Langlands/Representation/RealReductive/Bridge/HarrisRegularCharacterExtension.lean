import Langlands.Representation.RealReductive.CentralAdjoint
import Langlands.Representation.RealReductive.IntegratedOperatorTranslation
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRegular
import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrixTests
import Langlands.Shimura.PEL.HarrisNormOneBumpTests
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction

/-!
# Extending a regular character function from the norm-one group

Let `Θ₁` be a function on the norm-one group `G₁` of the Harris group `G`, continuous on the
regular set of `harrisSimilitude D C` and pairing with every Harris test as the trace of a
representation on which the centre acts by `χ⁻¹`. Pairing with the translates of the tests
by central norm-one elements shows that `Θ₁` is `χ⁻¹`-covariant under those elements on the
regular set. Extending by `χ⁻¹` along the positive scalars and by zero off the regular set
gives a function on `G` that is exactly `χ⁻¹`-covariant under the full centre. When the
regular set is conull, this extension is a regular character function in the Harris sense.
-/

noncomputable section

open MeasureTheory
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C

section Translate

variable {D}

/-- The right translate `g ↦ f(g k)` of a Harris test by a norm-one point `k`. -/
def rightTranslateTest {χ : Subgroup.center G →* ℂˣ} (k : G₁) (f : KottwitzReal.TestFunction σ χ) :
    KottwitzReal.TestFunction σ χ where
  toFun g := f.toFun (g * k.val)
  smooth := f.smooth.comp_mul_right k.val
  compact := by
    let : Module.Finite ℚ A := D.finite_rat
    exact f.compact.comp_homeomorph (Homeomorph.mulRight k)
  equivariant r g := by
    rw [mul_assoc]
    exact f.equivariant r (g * k.val)

omit [IsScalarTower E F A] in
@[simp] theorem rightTranslateTest_apply {χ : Subgroup.center G →* ℂˣ} (k : G₁)
    (f : KottwitzReal.TestFunction σ χ) (g : G) :
    (rightTranslateTest k f).toFun g = f.toFun (g * k.val) :=
  rfl

end Translate

section Covariance

include C in
/-- **Central covariance on the regular set.** Suppose that `Θ₁` is continuous on an open set
`U` of `G₁` and that, for every Harris test `f`, the trace of `π(f)` on `G₁` is the pairing
of `f` with `Θ₁`. If a norm-one point `z`, central in `G`, acts by the scalar `c₀` and
`z U ⊆ U`, then `Θ₁(z g) = c₀ Θ₁(g)` on `U`. -/
theorem eqOn_mul_of_hasTraceOn (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (μ : Measure G₁) [μ.IsHaarMeasure]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : G →* (V →L[ℂ] V)) (Θ₁ : G₁ → ℂ) {U : Set G₁} (hU : IsOpen U)
    (hΘ : ContinuousOn Θ₁ U)
    (htr : ∀ f : KottwitzReal.TestFunction σ χ,
      Integrable (fun g : G₁ => f.toFun g.val * Θ₁ g) μ ∧
        HasTraceOn π (normOne σ) μ f.toFun (∫ g : G₁, f.toFun g.val * Θ₁ g ∂μ))
    (z : G₁) (hzc : z.val ∈ Subgroup.center G) (c₀ : ℂ) (hz : ∀ x : V, π z.val x = c₀ • x)
    (hzU : ∀ g ∈ U, z * g ∈ U) :
    Set.EqOn (fun g => Θ₁ (z * g)) (fun g => c₀ * Θ₁ g) U := by
  let : Module.Finite ℚ A := D.finite_rat
  let F₀ : G₁ → ℂ := fun g => Θ₁ (z * g) - c₀ * Θ₁ g
  have hF : ContinuousOn F₀ U :=
    (hΘ.comp (continuous_const.mul continuous_id).continuousOn hzU).sub
      (continuousOn_const.mul hΘ)
  have hint (f : KottwitzReal.TestFunction σ χ) (_ : tsupport (fun g : G₁ => f.toFun g.val) ⊆ U) :
      ∫ g : G₁, f.toFun g.val * F₀ g ∂μ = 0 := by
    let f' := rightTranslateTest z⁻¹ f
    have hfun : f'.toFun = fun g => f.toFun (z.val⁻¹ * g) := by
      funext g
      change f.toFun (g * z.val⁻¹) = f.toFun (z.val⁻¹ * g)
      rw [Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hzc) g]
    obtain ⟨hint', htr'⟩ := htr f'
    obtain ⟨hint0, htr0⟩ := htr f
    have htrans := htr0.mul_left_translate z c₀ hz
    rw [← hfun] at htrans
    have heq := htr'.unique htrans
    have hshift : (fun g : G₁ => f.toFun g.val * Θ₁ (z * g)) =
        fun g : G₁ => f'.toFun (z * g).val * Θ₁ (z * g) := by
      funext g
      rw [hfun]
      change f.toFun g.val * Θ₁ (z * g) = f.toFun (z.val⁻¹ * (z.val * g.val)) * Θ₁ (z * g)
      rw [inv_mul_cancel_left]
    have hint1 : Integrable (fun g : G₁ => f.toFun g.val * Θ₁ (z * g)) μ := by
      rw [hshift]
      exact hint'.comp_mul_left z
    have hval : ∫ g : G₁, f.toFun g.val * Θ₁ (z * g) ∂μ =
        ∫ g : G₁, f'.toFun g.val * Θ₁ g ∂μ := by
      rw [hshift]
      exact integral_mul_left_eq_self (fun g : G₁ => f'.toFun g.val * Θ₁ g) z
    have hsplit : (fun g : G₁ => f.toFun g.val * F₀ g) =
        fun g : G₁ => f.toFun g.val * Θ₁ (z * g) - c₀ * (f.toFun g.val * Θ₁ g) := by
      funext g
      change f.toFun g.val * (Θ₁ (z * g) - c₀ * Θ₁ g) = _
      ring
    rw [hsplit, integral_sub hint1 (hint0.const_mul c₀), integral_const_mul, hval, heq,
      sub_self]
  have h0 := eqOn_zero_of_integral_normOneTest_eq_zero D C χ hχ μ hU hF hint
  intro g hg
  have := h0 hg
  change Θ₁ (z * g) - c₀ * Θ₁ g = 0 at this
  exact sub_eq_zero.mp this

end Covariance

section Extension

variable {D}

omit [IsScalarTower E F A] in
/-- Scalar points are central and multiply like the scalars. -/
theorem scalarCentral_mul (r s : ℝˣ) :
    scalarCentral σ (r * s) = scalarCentral σ r * scalarCentral σ s :=
  Subtype.ext (map_mul (scalarPoint σ) r s)

omit [IsScalarTower E F A] in
theorem scalarCentral_one : scalarCentral σ 1 = 1 :=
  Subtype.ext (map_one (scalarPoint σ))

omit [IsScalarTower E F A] in
/-- The normalized part of a central element is central. -/
theorem normalized_mem_center {z : G} (hz : z ∈ Subgroup.center G) :
    (normalized σ z).val ∈ Subgroup.center G :=
  Subgroup.mul_mem _ (Subgroup.inv_mem _ (scalarCentral σ (scale σ z)).property) hz

omit [IsScalarTower E F A] in
/-- A central element is its scalar part times its normalized part, in the centre. -/
theorem center_eq_scalarCentral_mul_normalized (z : Subgroup.center G) :
    z = scalarCentral σ (scale σ z.val) *
      ⟨(normalized σ z.val).val, normalized_mem_center z.property⟩ :=
  Subtype.ext (scalarPoint_mul_normalized σ z.val).symm

omit [IsScalarTower E F A] in
/-- Normalization is multiplicative, since scalar points are central. -/
theorem normalized_mul (z g : G) :
    normalized σ (z * g) = normalized σ z * normalized σ g := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ (z * g)))⁻¹ * (z * g) =
    (scalarPoint σ (scale σ z))⁻¹ * z * ((scalarPoint σ (scale σ g))⁻¹ * g)
  rw [scale_mul, map_mul, mul_inv_rev]
  have hcg : (scalarPoint σ (scale σ g))⁻¹ ∈ Subgroup.center G :=
    Subgroup.inv_mem _ (scalarCentral σ (scale σ g)).property
  have h1 := Subgroup.mem_center_iff.mp hcg ((scalarPoint σ (scale σ z))⁻¹ * z)
  calc (scalarPoint σ (scale σ g))⁻¹ * (scalarPoint σ (scale σ z))⁻¹ * (z * g)
      = ((scalarPoint σ (scale σ g))⁻¹ * ((scalarPoint σ (scale σ z))⁻¹ * z)) * g := by
        simp only [mul_assoc]
    _ = (scalarPoint σ (scale σ z))⁻¹ * z * ((scalarPoint σ (scale σ g))⁻¹ * g) := by
        rw [← h1]
        simp only [mul_assoc]

omit [IsScalarTower E F A] in
/-- The normalized part of a norm-one point is the point itself. -/
theorem normalized_normOne (g : G₁) : normalized σ g.val = g := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ g.val))⁻¹ * g.val = g.val
  rw [scale_normOne, map_one, inv_one, one_mul]

/-- **The extension of `Θ₁` to the Harris group**: `χ(scale g)⁻¹ Θ₁(normalized g)` when
the normalized part of `g` is regular for `harrisSimilitude D C`, and zero otherwise. -/
def harrisRegularCharacterExtension (χ : Subgroup.center G →* ℂˣ) (Θ₁ : G₁ → ℂ) (g : G) : ℂ :=
  letI : Module.Finite ℚ A := D.finite_rat
  open Classical in
  if (R).IsRegular (normalized σ g).val then
    (χ (scalarCentral σ (scale σ g)) : ℂ)⁻¹ * Θ₁ (normalized σ g) else 0

theorem harrisRegularCharacterExtension_of_isRegular (χ : Subgroup.center G →* ℂˣ)
    (Θ₁ : G₁ → ℂ) {g : G}
    (hg : letI : Module.Finite ℚ A := D.finite_rat; (R).IsRegular (normalized σ g).val) :
    harrisRegularCharacterExtension C χ Θ₁ g =
      (χ (scalarCentral σ (scale σ g)) : ℂ)⁻¹ * Θ₁ (normalized σ g) := by
  unfold harrisRegularCharacterExtension
  simp only [hg, ↓reduceIte]

theorem harrisRegularCharacterExtension_of_not_isRegular (χ : Subgroup.center G →* ℂˣ)
    (Θ₁ : G₁ → ℂ) {g : G}
    (hg : letI : Module.Finite ℚ A := D.finite_rat; ¬ (R).IsRegular (normalized σ g).val) :
    harrisRegularCharacterExtension C χ Θ₁ g = 0 := by
  unfold harrisRegularCharacterExtension
  simp only [hg, ↓reduceIte]

/-- On the norm-one group the extension is `Θ₁` on the regular set and zero elsewhere. -/
theorem harrisRegularCharacterExtension_normOne (χ : Subgroup.center G →* ℂˣ)
    (Θ₁ : G₁ → ℂ) (g : G₁) :
    letI : Module.Finite ℚ A := D.finite_rat
    open Classical in
    harrisRegularCharacterExtension C χ Θ₁ g.val = if (R).IsRegular g.val then Θ₁ g else 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  by_cases hg : (R).IsRegular g.val
  · have hg' : (R).IsRegular (normalized σ g.val).val := by rwa [normalized_normOne]
    rw [harrisRegularCharacterExtension_of_isRegular C χ Θ₁ hg', normalized_normOne,
      scale_normOne, scalarCentral_one, map_one, Units.val_one, inv_one, one_mul]
    simp only [hg, ↓reduceIte]
  · have hg' : ¬ (R).IsRegular (normalized σ g.val).val := by rwa [normalized_normOne]
    rw [harrisRegularCharacterExtension_of_not_isRegular C χ Θ₁ hg']
    simp only [hg, ↓reduceIte]

/-- **Exact central covariance of the extension.** If `Θ₁` is covariant on the regular set
under the norm-one central points, the extension is `χ⁻¹`-covariant under the full centre. -/
theorem harrisRegularCharacterExtension_mul (χ : Subgroup.center G →* ℂˣ) (Θ₁ : G₁ → ℂ)
    (hcov : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (z : G₁) (hz : z.val ∈ Subgroup.center G) (g : G₁), (R).IsRegular g.val →
        Θ₁ (z * g) = (χ ⟨z.val, hz⟩ : ℂ)⁻¹ * Θ₁ g)
    (z : Subgroup.center G) (g : G) :
    harrisRegularCharacterExtension C χ Θ₁ (z.val * g) =
      ((χ⁻¹ z : ℂˣ) : ℂ) * harrisRegularCharacterExtension C χ Θ₁ g := by
  let : Module.Finite ℚ A := D.finite_rat
  have hnz := normalized_mem_center z.property
  have hn : normalized σ (z.val * g) = normalized σ z.val * normalized σ g :=
    normalized_mul z.val g
  have hreg : (R).IsRegular (normalized σ (z.val * g)).val ↔
      (R).IsRegular (normalized σ g).val := by
    rw [hn]
    exact (R).isRegular_mul_iff_of_mem_center hnz _
  have hχz : (χ z : ℂ) = (χ (scalarCentral σ (scale σ z.val)) : ℂ) *
      (χ ⟨(normalized σ z.val).val, hnz⟩ : ℂ) := by
    conv_lhs => rw [center_eq_scalarCentral_mul_normalized z]
    rw [map_mul, Units.val_mul]
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  by_cases hg : (R).IsRegular (normalized σ g).val
  · rw [harrisRegularCharacterExtension_of_isRegular C χ Θ₁ (hreg.mpr hg),
      harrisRegularCharacterExtension_of_isRegular C χ Θ₁ hg, hn,
      hcov _ hnz _ hg, scale_mul, scalarCentral_mul, map_mul, Units.val_mul, hχz]
    field_simp
  · rw [harrisRegularCharacterExtension_of_not_isRegular C χ Θ₁ (mt hreg.mp hg),
      harrisRegularCharacterExtension_of_not_isRegular C χ Θ₁ hg, mul_zero]

/-- The extension is continuous on the regular semisimple set when `Θ₁` is continuous on the
regular set of `G₁` and `χ` is continuous on the positive scalars. -/
theorem continuousOn_harrisRegularCharacterExtension (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ)) (Θ₁ : G₁ → ℂ)
    (hΘ : letI : Module.Finite ℚ A := D.finite_rat
      ContinuousOn Θ₁ {g : G₁ | (R).IsRegular g.val}) :
    ContinuousOn (harrisRegularCharacterExtension C χ Θ₁) {γ | IsRegularSemisimple D C γ} := by
  let : Module.Finite ℚ A := D.finite_rat
  have hF : ContinuousOn (fun γ : G => (χ (scalarCentral σ (scale σ γ)) : ℂ)⁻¹ *
      Θ₁ (normalized σ γ)) {γ | IsRegularSemisimple D C γ} := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((hχ.comp (continuous_scale σ)).continuousOn).inv₀ fun _ _ => Units.ne_zero _
    · exact hΘ.comp (continuous_normalized σ).continuousOn
        fun γ hγ => harrisSimilitude_isRegular_normalized D C hγ
  refine hF.congr fun γ hγ => ?_
  exact harrisRegularCharacterExtension_of_isRegular C χ Θ₁
    (harrisSimilitude_isRegular_normalized D C hγ)

/-- **The extension is a Harris regular character function.** Suppose that `Θ₁` is
continuous on the regular set, covariant there under norm-one central points, that the
regular set is `μ`-conull, and that every Harris test pairs with `Θ₁` as the trace of `P`
on `G₁`. Then the extension is a regular character function of `P`. -/
theorem isRegularCharacterFunction_harrisRegularCharacterExtension
    (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ)) (Θ₁ : G₁ → ℂ)
    (hΘ : letI : Module.Finite ℚ A := D.finite_rat
      ContinuousOn Θ₁ {g : G₁ | (R).IsRegular g.val})
    (hcov : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (z : G₁) (hz : z.val ∈ Subgroup.center G) (g : G₁), (R).IsRegular g.val →
        Θ₁ (z * g) = (χ ⟨z.val, hz⟩ : ℂ)⁻¹ * Θ₁ g)
    (hae : letI : Module.Finite ℚ A := D.finite_rat
      ∀ᵐ g ∂μ, (R).IsRegular (g : G₁).val)
    (htr : ∀ f : KottwitzReal.TestFunction σ χ,
      Integrable (fun g : G₁ => f.toFun g.val * Θ₁ g) μ ∧
        HasTraceOn P.action (normOne σ) μ f.toFun (∫ g : G₁, f.toFun g.val * Θ₁ g ∂μ)) :
    P.IsRegularCharacterFunction μ χ (harrisRegularCharacterExtension C χ Θ₁) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hae' : (fun g : G₁ => harrisRegularCharacterExtension C χ Θ₁ g.val) =ᵐ[μ] Θ₁ := by
    filter_upwards [hae] with g hg
    rw [harrisRegularCharacterExtension_normOne]
    simp only [hg, ↓reduceIte]
  refine ⟨continuousOn_harrisRegularCharacterExtension C χ hχ Θ₁ hΘ,
    harrisRegularCharacterExtension_mul C χ Θ₁ hcov, fun f => ?_⟩
  have hmul : (fun g : G₁ => f.toFun g.val * harrisRegularCharacterExtension C χ Θ₁ g.val) =ᵐ[μ]
      fun g : G₁ => f.toFun g.val * Θ₁ g := by
    filter_upwards [hae'] with g hg
    rw [hg]
  obtain ⟨hint, htrace⟩ := htr f
  refine ⟨hint.congr hmul.symm, ?_⟩
  rw [integral_congr_ae hmul]
  exact htrace

end Extension

end Langlands.RealReductive.Bridge
