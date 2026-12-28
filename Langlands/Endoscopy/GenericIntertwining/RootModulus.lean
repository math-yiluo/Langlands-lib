import Langlands.Endoscopy.GenericIntertwining.RootTorus
import Langlands.HarmonicAnalysis.HaarLine.Basic

/-! # The positive half modulus in measured root coordinates -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining

open HaarModulus HarmonicAnalysis Aubert.General

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {D : Parabolic H}
    {B : Type*} [MeasurableSpace B] {ν : Measure B} {n : B → H}

/-- Root parameters giving a regular Haar measure on the full radical.
No normalization of this Haar measure is needed. -/
structure RadicalMeasure (D : Parabolic H) [MeasurableSpace D.N] (n : B → H) (ν : Measure B) where
  mem : ∀ x, n x ∈ D.N
  μ : Measure D.N
  haar : μ.IsHaarMeasure
  regular : μ.Regular
  measure : MeasurePreserving (fun x => (⟨n x, mem x⟩ : D.N)) ν μ

namespace RadicalMeasure
local notation "N₀" => LocalField.residueNormalizedAbsoluteValue

variable [MeasurableSpace D.N] [BorelSpace D.N] (c : RadicalMeasure D n ν)
    {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

omit [LocallyCompactSpace H] in
private theorem integral_conj [LocallyCompactSpace D.N]
    (g : Subgroup.normalizer (D.N : Set H)) (f : D.N → ℂ) :
    (∫ y, f ((normalizerConj D.N g).symm y) ∂c.μ) =
      ((normalizerCharacter D.N g : ℝ≥0) : ℝ) * ∫ y, f y ∂c.μ := by
  obtain ⟨h⟩ := ‹BorelSpace D.N›
  subst h
  let : MeasurableSpace D.N := borel D.N
  have := c.haar
  have := c.regular
  rw [integral_normalizerConj_symm, NNReal.smul_def, Complex.real_smul]

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] in
private theorem pull (f : D.N → ℂ) (hf : Continuous f) :
    (∫ x, f ⟨n x, c.mem x⟩ ∂ν) = ∫ y, f y ∂c.μ := by
  rw [← integral_map c.measure.measurable.aemeasurable hf.aestronglyMeasurable, c.measure.map_eq]

include c in
/-- Read the modulus from the action of inverse conjugation on the
parameters. Integrability is required only for the test and its translate. -/
theorem torus (m : Fˣ → H) (hm : ∀ a, m a ∈ D.M)
    (hu : IsUnimodularModulus D.N D.closed) (σ : Fˣ → B → B)
    (hc : ∀ a x, n x * m a = m a * n (σ a x))
    (hs : ∀ a (f : B → ℂ), Integrable f ν → Integrable (f ∘ σ a) ν →
      (∫ x, f (σ a x) ∂ν) = ((N₀ F a : ℝ) : ℂ) ^ 2 * ∫ x, f x ∂ν) :
    RootTorus D m := by
  let : LocallyCompactSpace D.N := D.closed.locallyCompactSpace
  have := c.haar
  refine ⟨hm, hu, fun a => ?_⟩
  let p : D.P := ⟨m a, D.split.levi_le (hm a)⟩
  let g := Subgroup.inclusion D.split.le_normalizer p
  let e := (normalizerConj D.N g).symm
  let r := fun x => (⟨n x, c.mem x⟩ : D.N)
  have he (x : B) : e (r x) = r (σ a x) := by
    apply Subtype.ext
    change (m a)⁻¹ * n x * m a = n (σ a x)
    rw [mul_assoc, hc, inv_mul_cancel_left]
  obtain ⟨f, hf⟩ := HaarLine.exists_integral_ne_zero c.μ
  have hi : Integrable (f ∘ r) ν := c.measure.integrable_comp_of_integrable
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  have hg := c.integral_conj g f
  have hne : (∫ x, f (r (σ a x)) ∂ν) ≠ 0 := by
    simp only [← he]
    rw [c.pull (fun y => f (e y)) (f.continuous.comp e.continuous), hg]
    exact mul_ne_zero (by exact_mod_cast normalizerCharacter_ne_zero D.N g) hf
  have hi' : Integrable ((f ∘ r) ∘ σ a) ν := by
    by_contra h
    exact hne (integral_undef h)
  have hscale := hs a _ hi hi'
  simp only [Function.comp_apply, ← he] at hscale
  rw [c.pull (fun y => f (e y)) (f.continuous.comp e.continuous), hg,
    c.pull f f.continuous] at hscale
  have heq : ((normalizerCharacter D.N g : ℝ≥0) : ℝ) = (N₀ F a) ^ 2 := by
    exact_mod_cast mul_right_cancel₀ hf hscale
  have hpos : 0 < N₀ F a := (AbsoluteValue.pos_iff _).mpr a.ne_zero
  change (halfCharacter D.N D.P D.split.le_normalizer p : ℂ) = _
  rw [halfCharacter_apply, Real.coe_sqrt, show restrictCharacter D.N D.P
    D.split.le_normalizer p = normalizerCharacter D.N g from rfl, heq, Real.sqrt_sq hpos.le]
  unfold TateRecovery.absPower
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hpos]

section Split
open GroupScheme.SplitExistence SL2

theorem split [MeasurableSpace F] [BorelSpace F] {dx : Measure F} [dx.IsAddHaarMeasure]
    {ι : G F →* H} (c : RadicalMeasure D (fun x => ι (sl2Upper x)) dx)
    (hm : ∀ a, ι (sl2Diag a) ∈ D.M) (hu : IsUnimodularModulus D.N D.closed) :
    RootTorus D (fun a => ι (sl2Diag a)) := by
  refine c.torus _ hm hu (fun a x => ((a : F) ^ 2)⁻¹ * x) ?_ ?_
  · intro a x
    rw [← map_mul, ← map_mul, root_action, mul_inv_cancel_left₀ (pow_ne_zero 2 a.ne_zero)]
  · intro a f _ _
    rw [SU21.integral_comp_mul_left dx (inv_ne_zero (pow_ne_zero 2 a.ne_zero)) f,
      map_inv₀, map_pow, inv_inv, Complex.ofReal_pow]

end Split

section Unitary
open SU21 GroupScheme.SU3Root
open private SU21.normInv SU21.algebraMap_normInv SU21.normInv_ne_zero SU21.abs_normInv
  SU21.abs_scale from Langlands.Endoscopy.SU21.JacquetProof

variable {E : Type*} [Field E] [CharZero F] [CharZero E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    {dx : Measure E} [dx.IsAddHaarMeasure] {dy : Measure (TraceZero F E)}
    [dy.IsAddHaarMeasure] [SFinite dx] [SFinite dy]

local notation "τ" => conjugation F E

/-- The two coordinates of the multipliable radical contribute equal
absolute Jacobians to the inverse conjugation integral. -/
theorem unitary {ι : group F E →* H}
    (c : RadicalMeasure D (fun b : E × TraceZero F E => ι (SU21.n b.1 b.2)) (dx.prod dy))
    (hm : ∀ a, ι (m F E a) ∈ D.M) (hu : IsUnimodularModulus D.N D.closed) :
    RootTorus D (fun a => ι (m F E a)) := by
  let u (a : Eˣ) := τ (a : E) / (a : E) ^ 2
  let r (a : Eˣ) := SU21.normInv (F := F) a
  let σ (a : Eˣ) (b : E × TraceZero F E) := (u a * b.1, lineMap b.2 (r a))
  refine c.torus _ hm hu σ ?_ ?_
  · intro a b
    rw [← map_mul, ← map_mul, n_mul_m _ _ a _ (SU21.algebraMap_normInv (F := F) a)]
  · intro a f hi hi'
    have h0 : u a ≠ 0 := div_ne_zero (barUnit (fieldInvolution F E) a).ne_zero
      (pow_ne_zero 2 a.ne_zero)
    rw [integral_prod (fun x => f (σ a x)) hi', integral_prod _ hi]
    have hy (x : E) : (∫ y, f (σ a (x, y)) ∂dy) =
        ((N₀ E a : ℝ) : ℂ) * ∫ y, f (u a * x, y) ∂dy := by
      have he := integral_comp_lineMap dy (SU21.normInv_ne_zero (F := F) a)
        (fun y => f (u a * x, y))
      rw [SU21.abs_normInv, inv_inv] at he
      exact he
    have hx := integral_comp_mul_left dx h0 (fun x => ∫ y, f (x, y) ∂dy)
    rw [show N₀ E (u a) = _ from SU21.abs_scale (F := F) a, inv_inv] at hx
    simp only [hy, integral_const_mul, hx, sq, mul_assoc]

end Unitary

end RadicalMeasure
end Langlands.Endoscopy.GenericIntertwining
