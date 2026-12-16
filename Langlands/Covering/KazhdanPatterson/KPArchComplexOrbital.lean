import Langlands.Covering.KazhdanPatterson.KPArchDiagonalQuotient
import Langlands.Covering.KazhdanPatterson.KPArchOrbitWeyl
import Langlands.Covering.KazhdanPatterson.KPArchAbelPowers

/-! # Abel transforms and orbital integrals of powers over the complex numbers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.Archimedean
open BaseChange TraceFormula QuotientIntegration Langlands.Analysis
open MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator CompactlySupported
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "T" => complexDiagonal k
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (e : E ≃ₜ* Langlands.GeneralLinear k ℂ) (x : E) (p : Langlands.GeneralLinear k ℂ)
  {a : Fin k → ℂˣ} (hx : p⁻¹ * e x * p = diagonalUnits a) (ha : Function.Injective a)
local notation "H" => twistedCentralizer (MonoidHom.id E) x

/-- Coset coordinates for a regular diagonalization in a complex matrix model. -/
def diagonalCosets (hx : p⁻¹ * e x * p = diagonalUnits a) (ha : Function.Injective a) :
    LeftQuotient H ≃ₜ LeftQuotient T :=
  Homeomorph.Quotient.congr (e.toHomeomorph.trans (Homeomorph.mulLeft p⁻¹)) (by
    intro u v
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change v * u⁻¹ ∈ H ↔ (p⁻¹ * e v) * (p⁻¹ * e u)⁻¹ ∈ T
    rw [twistedCentralizer_id, ← centralizer_diagonalUnits ha,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
      ← e.injective.eq_iff, ← hx]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      mul_right_inj]
    simp only [← mul_assoc, mul_left_inj])

omit [IsTopologicalGroup E] in
theorem diagonalCosets_mk (y : E) : diagonalCosets e x p hx ha (leftQuotientMap H y) =
    leftQuotientMap T (p⁻¹ * e y) := rfl

omit [IsTopologicalGroup E] in
theorem diagonalCosets_symm_mk (y : G) :
    (diagonalCosets e x p hx ha).symm (leftQuotientMap T y) =
      leftQuotientMap H (e.symm (p * y)) := by
  apply (diagonalCosets e x p hx ha).injective
  rw [Homeomorph.apply_symm_apply, diagonalCosets_mk, e.apply_symm_apply, inv_mul_cancel_left]

private theorem invariant_diagonalCosets (ν : Measure (LeftQuotient H))
    (hi : ∀ y, MeasurePreserving (rightTranslate H y) ν ν) (g : G) :
    MeasurePreserving (rightTranslate T g) (ν.map (diagonalCosets e x p hx ha))
      (ν.map (diagonalCosets e x p hx ha)) := by
  let j := diagonalCosets e x p hx ha
  have he : rightTranslate T g ∘ j = j ∘ rightTranslate H (e.symm g) := by
    funext q
    induction q using Quotient.inductionOn with
    | h y =>
      change leftQuotientMap T (p⁻¹ * e y * g) = leftQuotientMap T (p⁻¹ * e (y * e.symm g))
      rw [map_mul, e.apply_symm_apply, mul_assoc]
  refine ⟨(rightTranslate T g).measurable, ?_⟩
  rw [Measure.map_map (rightTranslate T g).measurable j.measurable, he,
    ← Measure.map_map j.measurable (hi _).measurable, (hi _).map_eq]

include hx in
omit [IsTopologicalGroup E] in
theorem diagonal_power (m : ℕ) : p⁻¹ * e x ^ m * p = diagonalUnits (a ^ m) := by
  have h : (p⁻¹ * e x * p) ^ m = p⁻¹ * e x ^ m * p := by
    simpa only [inv_inv] using (_root_.conj_pow (a := p⁻¹) (b := e x) (i := m))
  rw [← h, hx, map_pow]

include hx ha in
/-- All powers with distinct eigenvalues use the original centralizer quotient and
one scalar, independent of the power and of the test. -/
theorem complex_power_orbital (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ y, MeasurePreserving (rightTranslate H y) ν ν) :
    ∃ c : ℂ, ∀ (m : ℕ), Function.Injective (a ^ m) → ∀ F : G → ℂ, Continuous F → BiUnitary F →
      (‖weylDiscriminant (e x ^ m)‖ : ℂ) * orbitalIntegral x ν (fun g => F (e g ^ m)) =
        c * abelTransform F (logModuli (a ^ m)) := by
  let j := diagonalCosets e x p hx ha
  have : (ν.map j).Regular := Measure.Regular.map j
  obtain ⟨c,hc⟩ := exists_integral_upperCoset (ν.map j) (invariant_diagonalCosets e x p hx ha ν hi)
  refine ⟨c, fun m hm F hf hu => ?_⟩
  let f := twistedOrbitFunction (MonoidHom.id E) x (fun g => F (e g ^ m))
  have ht : Continuous f := by
    apply continuous_quot_lift
    exact hf.comp ((e.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)).pow m)
  have ht' : Continuous (fun q => f (j.symm q)) := ht.comp j.symm.continuous
  have he (g : G) : f (j.symm (leftQuotientMap T g)) = F (g⁻¹ * diagonalUnits (a ^ m) * g) := by
    rw [diagonalCosets_symm_mk]
    change F (e ((e.symm (p * g))⁻¹ * x * e.symm (p * g)) ^ m) = _
    have h : ((p*g)⁻¹ * e x * (p*g)) ^ m = (p*g)⁻¹ * e x ^ m * (p*g) := by
      simpa only [inv_inv] using (_root_.conj_pow (a := (p*g)⁻¹) (b := e x) (i := m))
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply, h, ← diagonal_power e x p hx, mul_inv_rev]
    simp only [mul_assoc]
  have hi' (g : G) (u : K) : f (j.symm (leftQuotientMap T (g * u.val))) =
      f (j.symm (leftQuotientMap T g)) := by
    rw [he, he, mul_inv_rev, mul_assoc, ← mul_assoc _ g, ← mul_assoc _ _ u.val,
      hu.1, mul_assoc, ← Subgroup.coe_inv, hu.2, mul_assoc]
  have hq : orbitalIntegral x ν (fun g => F (e g ^ m)) = c * upperOrbital F (a ^ m) := by
    change (∫ q, f q ∂ν) = _
    have h : (∫ q, f q ∂ν) = ∫ q, f (j.symm q) ∂(ν.map j) := by
      rw [integral_map j.measurable.aemeasurable ht'.aestronglyMeasurable]
      simp only [Homeomorph.symm_apply_apply]
    rw [h, hc _ ht' hi', upperOrbital]
    simp only [upperCoset, he]
  have hw := weylDiscriminant_conj p⁻¹ (e x ^ m)
  rw [inv_inv, diagonal_power e x p hx] at hw
  rw [hq, ← hw, mul_left_comm, weyl_upperOrbital hm hf hu.2]

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable [MeasurableSpace (Langlands.GeneralLinear k ℂ)] [BorelSpace (Langlands.GeneralLinear k ℂ)]
  (μ : Measure (Langlands.GeneralLinear k ℂ)) [IsHaarMeasure μ]
local notation "PowTest" => compactlySupportedMulConvolutionPowers μ

include hx in
/-- The power-map identity for every positive convolution power of the radial pair. -/
theorem radial_powers_orbital {n : ℕ} (hn : 0 < n) (han : Function.Injective (a ^ n))
    (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ y, MeasurePreserving (rightTranslate H y) ν ν) (C : ℝ) (j : ℕ) :
    (‖weylDiscriminant (e x)‖ : ℂ) *
        orbitalIntegral x ν (fun g => PowTest (radialSource k hn C) j (e g)) =
      ((n : ℂ) ^ k)⁻¹ ^ j * ((‖weylDiscriminant (e x ^ n)‖ : ℂ) *
        orbitalIntegral x ν (fun g => PowTest (radialTarget k C) j (e g ^ n))) := by
  have ha' : Function.Injective a := by
    intro i l h
    apply han
    simp only [Pi.pow_apply, h]
  obtain ⟨c,hc⟩ := complex_power_orbital e x p hx ha' ν hi
  have h₁ := hc 1 (by simpa using ha') (PowTest (radialSource k hn C) j)
    (PowTest (radialSource k hn C) j).continuous
    ((biUnitary_radialSource k hn C).powers μ j)
  simp only [pow_one] at h₁
  have h₂ := hc n han (PowTest (radialTarget k C) j) (PowTest (radialTarget k C) j).continuous
    ((biUnitary_radialTarget k C).powers μ j)
  rw [h₁, h₂, logModuli_pow, abelTransform_radialSource_powers, mul_left_comm]

end Langlands.KazhdanPatterson.KPArchRadial
