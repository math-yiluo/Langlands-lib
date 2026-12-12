import Langlands.BaseChange.Unitary.SimilitudeChartNormUnits
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeTwist
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeInjectivity
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Chart norm pairs vanish off the scalar norm condition

See `SimilitudeChartNormVanishing.md`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis Real

namespace Langlands.BaseChange.Unitary

section Characters

/-- The character `r ↦ exp (2πi r)` of `ℚ/ℤ`, with values in `ℂˣ`. -/
def rationalCircleCharacter : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    { toFun := fun r => Additive.ofMul
        (Units.mk0 (Complex.exp (2 * π * Complex.I * r)) (Complex.exp_ne_zero _))
      map_zero' := by
        apply Additive.toMul.injective
        ext
        simp
      map_add' := fun r s => by
        apply Additive.toMul.injective
        ext
        simp [mul_add, Complex.exp_add] }
    (by
      intro r hr
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hr
      apply Additive.toMul.injective
      ext
      have h : (2 * π * Complex.I * ((k • (1 : ℚ) : ℚ) : ℂ)) = k * (2 * π * Complex.I) := by
        rw [zsmul_eq_mul, mul_one, Rat.cast_intCast]
        ring
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Units.val_mk0, toMul_zero,
        Units.val_one]
      rw [h, Complex.exp_int_mul_two_pi_mul_I])

theorem rationalCircleCharacter_eq_zero {x : AddCircle (1 : ℚ)}
    (h : rationalCircleCharacter x = 0) : x = 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : Complex.exp (2 * π * Complex.I * r) = 1 := by
    have h2 := congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) h
    simpa [rationalCircleCharacter] using h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hr : ((r : ℚ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hk]
    ring
  have hr' : r = k := by exact_mod_cast hr
  rw [QuotientAddGroup.eq_zero_iff, hr']
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩

/-- An element outside a subgroup of a commutative group is separated from the subgroup by a
complex character. -/
theorem exists_character_ne_one {A : Type*} [CommGroup A] (Λ : Subgroup A) {a : A}
    (ha : a ∉ Λ) : ∃ ω : A →* ℂˣ, (∀ b ∈ Λ, ω b = 1) ∧ ω a ≠ 1 := by
  have hq : Additive.ofMul (QuotientGroup.mk a : A ⧸ Λ) ≠ 0 := by
    intro h
    apply ha
    have h1 : (QuotientGroup.mk a : A ⧸ Λ) = 1 := Additive.ofMul.injective h
    exact (QuotientGroup.eq_one_iff a).mp h1
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq
  refine ⟨(MonoidHom.toAdditive.symm (rationalCircleCharacter.comp c)).comp
    (QuotientGroup.mk' Λ), fun b hb => ?_, fun h => hc ?_⟩
  · have hb' : Additive.ofMul (QuotientGroup.mk b : A ⧸ Λ) = 0 :=
      congrArg Additive.ofMul ((QuotientGroup.eq_one_iff b).mpr hb)
    change Additive.toMul (rationalCircleCharacter (c (Additive.ofMul (QuotientGroup.mk b)))) = 1
    rw [hb', map_zero, map_zero, toMul_zero]
  · apply rationalCircleCharacter_eq_zero
    exact Additive.toMul.injective h

end Characters

section Chart

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Nonempty I] in
/-- A character of the multiplier orders that is trivial on `normOrdLattice` is trivial at the
torus norm of every extension torus point with nonzero Satake coefficient. -/
theorem character_torusNorm_eq_one (c : ChartMultiplierConstraint)
    {φ : SchwartzBruhat (D.Jₑ c)} {Φ : SchwartzBruhat D.Pₑ}
    (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ)
    (ω : Multiplicative (I → ℤ) →* ℂˣ) (hω : ∀ b ∈ D.normOrdLattice c, ω b = 1)
    (t : D.Tₑ) (ht : D.satakeCoefficientₑ Φ t ≠ 0) :
    ω (D.multiplierOrdHom₀ (D.ν₀ (D.torusι₀ (D.torusNorm t)))) = 1 := by
  have hmem : D.multiplierOrdₑ (D.νₑ (D.torusιₑ t)) ∈
      D.multiplierOrdₑ '' (D.Cₑ c : Set D.Aₑ) := by
    by_contra hn
    exact ht (D.satakeCoefficientₑ_eq_zero c hΦ t hn)
  obtain ⟨t', ht', heq⟩ := (D.multiplierOrdₑ_mem_iff c t).mp hmem
  have hK := D.torusι₀_inv_mul_mem_K₀ (D.cartanOrd₀_torusNorm_eq heq)
  have hord : D.multiplierOrdHom₀ (D.ν₀ (D.torusι₀ ((D.torusNorm t')⁻¹ * D.torusNorm t))) = 1 := by
    have h0 := D.multiplierOrd₀_ν₀_of_mem_K hK
    change Multiplicative.ofAdd (D.multiplierOrd₀ _) = 1
    rw [h0]
    rfl
  have hsplit : D.torusNorm t = D.torusNorm t' * ((D.torusNorm t')⁻¹ * D.torusNorm t) :=
    (mul_inv_cancel_left _ _).symm
  have hlat : D.multiplierOrdHom₀ (D.ν₀ (D.torusι₀ (D.torusNorm t'))) ∈ D.normOrdLattice c := by
    rw [D.ν₀_torusNorm]
    exact ⟨D.scalarNorm (D.νₑ (D.torusιₑ t')),
      ⟨D.νₑ (D.torusιₑ t'), ⟨⟨D.torusιₑ t', rfl⟩, ht'⟩, rfl⟩, rfl⟩
  rw [hsplit, map_mul D.torusι₀, map_mul D.ν₀, map_mul D.multiplierOrdHom₀, hord, mul_one]
  exact hω _ hlat

/-- Clause of `ChartSatakeComparison` on the vanishing of chart norm pairs off the scalar norm
condition, assuming the injectivity of the product Satake transform. If `f` and `φ` form a chart
norm pair for the normalized chart torus Haar measures, then `f` vanishes at every ordinary
chart point that does not satisfy the scalar norm condition. -/
theorem eq_zero_of_not_scalarNormCondition (hinj : ProductSatakeInjectivity D)
    (c : ChartMultiplierConstraint)
    {f : SchwartzBruhat (D.J₀ c)} {F : SchwartzBruhat D.P₀}
    {φ : SchwartzBruhat (D.Jₑ c)} {Φ : SchwartzBruhat D.Pₑ}
    (hF : IsChartSphericalExtension (D.J₀ c) D.K₀ f F)
    (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ)
    (h : D.IsChartNormPair c (D.chartTorusHaar₀ c) (D.chartTorusHaarₑ c) f φ)
    (γ : D.J₀ c) (hγ : ¬D.ScalarNormCondition c γ) : f γ = 0 := by
  have hP : D.IsProductNormPair F Φ := (D.isChartNormPair_iff c hF hΦ).mp h
  have hlam : D.multiplierOrdHom₀ (D.ν₀ γ.val) ∉ D.normOrdLattice c := fun hm =>
    hγ (D.scalarNormCondition_of_mem_normOrdLattice c γ hm)
  obtain ⟨ω₁, hω₁, hω₁γ⟩ := exists_character_ne_one _ hlam
  let ω : D.A₀ →* ℂˣ := ω₁.comp D.multiplierOrdHom₀
  have hω : ∀ k ∈ D.K₀, ω (D.ν₀ k) = 1 := by
    intro k hk
    have h0 := D.multiplierOrd₀_ν₀_of_mem_K hk
    change ω₁ (Multiplicative.ofAdd (D.multiplierOrd₀ (D.ν₀ k))) = 1
    rw [h0]
    exact map_one ω₁
  let ω' : D.T₀ →* ℂˣ := ω.comp (D.ν₀.comp D.torusι₀)
  let H : SchwartzBruhat D.P₀ := D.multiplierTwistTest ω hω F
  have hH : H ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀ :=
    D.multiplierTwistTest_mem_biInvariant ω hω hF.spherical
  have hS : ∀ χ : D.UnramifiedProductCharacter, D.satakeTransform₀ H χ.val = 0 := by
    intro χ
    have hχω : ∀ t, D.torusι₀ t ∈ D.K₀ → (χ.val * ω') t = 1 := by
      intro t ht
      rw [MonoidHom.mul_apply, χ.property t ht, one_mul]
      exact hω _ ht
    have e1 := hP.2.2 χ
    have e2 := hP.2.2 ⟨χ.val * ω', hχω⟩
    have e3 : D.satakeTransformₑ Φ (D.torusNormCharacter (χ.val * ω')) =
        D.satakeTransformₑ Φ (D.torusNormCharacter χ.val) := by
      unfold satakeTransformₑ
      congr 1
      funext t
      by_cases ht : D.satakeCoefficientₑ Φ t = 0
      · rw [ht, zero_mul, zero_mul]
      · have h1 : ω' (D.torusNorm t) = 1 :=
          D.character_torusNorm_eq_one c hΦ ω₁ hω₁ t ht
        simp only [torusNormCharacter, MonoidHom.comp_apply, MonoidHom.mul_apply, h1, mul_one]
    change D.satakeTransform₀ (D.multiplierTwist ω F) χ.val = 0
    rw [D.satakeTransform₀_multiplierTwist ω hω hF.spherical χ.val χ.property]
    change D.satakeTransform₀ F (χ.val * ω') - D.satakeTransform₀ F χ.val = 0
    rw [e2, e1, e3, sub_self]
  have hH0 : H = 0 := hinj H hH hS
  have hγ0 : H γ.val = 0 := by rw [hH0]; rfl
  rw [multiplierTwistTest_apply] at hγ0
  have hne : (ω (D.ν₀ γ.val) : ℂ) - 1 ≠ 0 := by
    intro h0
    apply hω₁γ
    exact Units.ext (sub_eq_zero.mp h0)
  rw [← hF.apply_of_mem γ.property]
  exact (mul_eq_zero.mp hγ0).resolve_right hne

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
