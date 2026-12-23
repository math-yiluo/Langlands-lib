import Langlands.Endoscopy.LieGlobal.AdelicPhase
import Langlands.Global.QuadraticPhasePoisson

/-! # The global quadratic phase by shifted lattice summation -/

noncomputable section
open NumberField MeasureTheory MeasureTheory.Measure
open scoped Matrix ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Global.WeilSiegel Langlands.Automorphic.CuspidalWhittaker

universe u
namespace AdelicPhase

variable {k : Type u} [Field k] [NumberField k] {n : ℕ}

local instance : MeasurableSpace (RowVector k n) := borel _
local instance : BorelSpace (RowVector k n) := ⟨rfl⟩
local instance : MeasurableSpace (RowQuotient k n) := borel _
local instance : BorelSpace (RowQuotient k n) := ⟨rfl⟩
local instance : T2Space (RowQuotient k n) :=
  inferInstanceAs (T2Space (Fin 1 → Fin n → AdeleQuotient k))

variable {ψ : AddChar (Adeles k) ℂ} (hψ : IsStandardAdditiveCharacter k ψ)
  {f : RowVector k n → ℂ}

/-- Domination only uses the absolute value. -/
private theorem same_norm {g : RowVector k n → ℂ} (hd : IsRowDominated k n f)
    (he : ∀ x, ‖g x‖ = ‖f x‖) : IsRowDominated k n g := by
  obtain ⟨a, ha, hs, hn⟩ := hd
  refine ⟨a, ha, fun x hx => hs x ?_, fun N => ?_⟩
  · exact norm_ne_zero_iff.mp ((he x) ▸ norm_ne_zero_iff.mpr hx)
  · obtain ⟨C, hC⟩ := hn N
    exact ⟨C, fun x => by rw [he]; exact hC x⟩

section
variable [CompactSpace (AdeleQuotient k)]

/-- Periodize the norm on the compact quotient to control the integral upstairs. -/
theorem integrable_row (hc : Continuous f) (hd : IsRowDominated k n f) :
    Integrable f (rectangleMeasure k 1 n) := by
  let g := fun x => (‖f x‖ : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hc.norm
  have hd' : IsRowDominated k n g := same_norm hd (by intro x; simp [g])
  let p := quotientPeriodization k n g hg hd'
  have := matrixQuotientHaar_isAddHaarMeasure k 1 n
  have hi : Integrable p (matrixQuotientHaar k 1 n) :=
    p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_eq_lintegral_periodization k n (fun x => ‖f x‖ₑ) hc.measurable.enorm.aemeasurable
    (fun y => ‖p y‖ₑ) _ p.continuous.measurable.enorm.aemeasurable]
  · exact hi.hasFiniteIntegral
  intro x
  unfold p
  rw [quotientPeriodization_mk, periodization, ← (ratRowEquiv k n).tsum_eq]
  change (∑' C, ‖f (ratRow k n C + x)‖ₑ) = ‖∑' C, (‖f (ratRow k n C + x)‖ : ℂ)‖ₑ
  rw [← Complex.ofReal_tsum, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun i => norm_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) (summable_norm_periodization k n hd x)]
  simp only [ofReal_norm]

include hψ in
/-- Evaluate the Fourier series of the periodization at `-x`. -/
theorem row_shift (hc : Continuous f) (hi : Integrable f (rectangleMeasure k 1 n))
    (hd : IsRowDominated k n f)
    (hs : Summable fun C => ‖fourierTransform k n ψ f (ratRow k n C)‖) (x : RowVector k n) :
    HasSum (fun C => fourierTransform k n ψ f (ratRow k n C) * pairingCharacter k ψ n C x)
      (∑' C, f (ratRow k n C - x)) := by
  have := matrixQuotientHaar_isAddHaarMeasure k 1 n
  have hcoeff := fourierCoeff_quotientPeriodization k n ψ hψ hc hi hd
  have hsum : Summable fun C => ‖fourierCoeff (matrixQuotientHaar k 1 n)
      (quotientCharacter k ψ hψ n) (quotientPeriodization k n f hc hd) C‖ := by
    simp_rw [hcoeff]
    exact (Equiv.neg (RatRow k n)).summable_iff.mpr hs
  have h := hasSum_fourierCoeff (matrixQuotientHaar k 1 n)
    (isCharacterFamily_quotientCharacter k ψ hψ n) (quotientCharacter_separates k ψ hψ n)
    (integral_quotientCharacter k ψ hψ n) (quotientPeriodization k n f hc hd) hsum
    (matrixQuotientMap (-x))
  have he (C : RatRow k n) : pairingCharacter k ψ n (-C) (-x) = pairingCharacter k ψ n C x := by
    simp only [pairingCharacter, Matrix.neg_apply, map_neg, neg_mul_neg]
  have h' := (Equiv.neg (RatRow k n)).hasSum_iff.mpr h
  simpa only [Function.comp_def, Equiv.neg_apply, hcoeff, neg_neg, quotientCharacter_mk, he,
    quotientPeriodization_mk, periodization, sub_eq_add_neg] using h'

include hψ in
/-- The Fourier transform of the modulation is a translate, so its rational
values are absolutely summable by the periodization bound. -/
theorem modulated_shift (hf : f ∈ schwartzBruhat k n) (x t : RowVector k n) :
    let g := fun y : RowVector k n => f y * ψ (∑ j, y 0 j * t 0 j)
    HasSum (fun C => fourierTransform k n ψ g (ratRow k n C) * pairingCharacter k ψ n C x)
      (∑' C, g (ratRow k n C - x)) := by
  obtain ⟨hc, hi, hd⟩ := schwartzBruhat_properties k n hf
  intro g
  have hgc : Continuous g := hc.mul (hψ.1.comp (continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem 0 j).mul continuous_const))
  refine row_shift hψ hgc (integrable_mul_pairing k n ψ hψ hi t)
    (same_norm hd (by intro y; simp only [g, norm_mul, hψ.2.2.2, mul_one])) ?_ x
  have he (z : RowVector k n) :
      fourierTransform k n ψ g z = fourierTransform k n ψ f (z + t) := by
    unfold fourierTransform
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp only [g, Matrix.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
      ring
  simp_rw [he]
  exact summable_norm_periodization k n (fourierTransform_properties k n ψ hψ hf).2 t

end

variable (B : RationalGL k n)

def form (x y : RowVector k n) : Adeles k :=
  ∑ j, x 0 j * (y * (AdelicGL.rational k n B).val) 0 j

theorem form_left (x y z : RowVector k n) :
    form B (x + y) z = form B x z + form B y z := by
  simp only [form, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem form_right (x y z : RowVector k n) :
    form B x (y + z) = form B x y + form B x z := by
  simp only [form, Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem form_symm (hB : B.valᵀ = B.val) (x y : RowVector k n) : form B y x = form B x y := by
  have ht : (AdelicGL.rational k n B).valᵀ = (AdelicGL.rational k n B).val := by
    ext i j
    have hij : B.val j i = B.val i j := congrArg (fun m => m i j) hB
    simp only [Matrix.transpose_apply, AdelicGL.rational_apply, hij]
  unfold form
  conv_lhs => arg 2; ext j; rw [mul_comm]
  rw [rowPairing_mul, ht]

def polar (h : IsStandardAdditiveCharacter k ψ) (x y : RowVector k n) : Circle :=
  ⟨ψ (form B x y), mem_sphere_zero_iff_norm.mpr (h.2.2.2 _)⟩

def phase (h : IsStandardAdditiveCharacter k ψ) (x : RowVector k n) : Circle :=
  ⟨halfPhase B ψ x, mem_sphere_zero_iff_norm.mpr (h.2.2.2 _)⟩

theorem polar_right (x y z : RowVector k n) :
    polar B hψ x (y + z) = polar B hψ x y * polar B hψ x z := by
  apply Circle.ext
  rw [Circle.coe_mul]
  exact congrArg ψ (form_right B x y z) |>.trans (AddChar.map_add_eq_mul _ _ _)

theorem polar_left (x y z : RowVector k n) :
    polar B hψ (x + y) z = polar B hψ x z * polar B hψ y z := by
  apply Circle.ext
  rw [Circle.coe_mul]
  exact congrArg ψ (form_left B x y z) |>.trans (AddChar.map_add_eq_mul _ _ _)

theorem phase_add (hB : B.valᵀ = B.val) (x y : RowVector k n) :
    phase B hψ (x + y) = phase B hψ x * phase B hψ y * polar B hψ x y := by
  let a := algebraMap k (Adeles k) (2 : k)⁻¹
  have ha : a * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one, a] using
      congrArg (algebraMap k (Adeles k)) (inv_mul_cancel₀ (two_ne_zero : (2 : k) ≠ 0))
  apply Circle.ext
  rw [Circle.coe_mul, Circle.coe_mul]
  change ψ (a * form B (x + y) (x + y)) =
    ψ (a * form B x x) * ψ (a * form B y y) * ψ (form B x y)
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, form_left, form_right,
    form_right, form_symm B hB x y]
  congr 1
  linear_combination form B x y * ha

private def indexEquiv : RatRow k n ≃ RatRow k n where
  toFun v := v * B.val
  invFun v := v * B.inv
  left_inv v := by simp only [Matrix.mul_assoc, B.val_inv, Matrix.mul_one]
  right_inv v := by simp only [Matrix.mul_assoc, B.inv_val, Matrix.mul_one]

private theorem ratRow_index (v : RatRow k n) :
    ratRow k n (indexEquiv B v) = ratRow k n v * (AdelicGL.rational k n B).val := by
  apply Matrix.ext
  intro i j
  change algebraMap k (Adeles k) ((v * B.val) i j) = _
  simp only [Matrix.mul_apply, _root_.map_sum, map_mul, ratRow, Matrix.map_apply,
    AdelicGL.rational_apply]

theorem phase_lattice (γ : rowLattice k n) : phase B hψ γ = 1 := by
  obtain ⟨v, rfl⟩ := (ratRowEquiv k n).surjective γ
  apply Circle.ext
  change halfPhase B ψ (ratRow k n v) = (1 : ℂ)
  rw [halfPhase, ← ratRow_index]
  have h := hψ.2.2.1 ((2 : k)⁻¹ * ∑ j, v 0 j * indexEquiv B v 0 j)
  simpa only [ratRow, Matrix.map_apply, map_mul, _root_.map_sum] using h

include hψ in
theorem continuous_halfPhase : Continuous (halfPhase B ψ) := by
  have hc : Continuous (fun x : RowVector k n => x * (AdelicGL.rational k n B).val) :=
    continuous_id.matrix_mul continuous_const
  exact hψ.1.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem 0 j).mul (hc.matrix_elem 0 j)))

private theorem shifted_term [CompactSpace (AdeleQuotient k)] (y : RowVector k n) (C : RatRow k n) :
    phaseFourier (rectangleMeasure k 1 n) (polar B hψ)
      (phaseTranslate (polar B hψ) f y) (ratRow k n C) =
    fourierTransform k n ψ (fun x => f x * ψ (form B x y))
      (ratRow k n (indexEquiv B C)) * pairingCharacter k ψ n (indexEquiv B C) y := by
  have he (x : RowVector k n) : (polar B hψ x (ratRow k n C) : ℂ) =
      pairingCharacter k ψ n (indexEquiv B C) x := by
    change ψ (form B x (ratRow k n C)) = _
    rw [form, ← ratRow_index]
    rfl
  rw [phaseFourier, ← integral_add_left_eq_self (μ := rectangleMeasure k 1 n)
    (fun x => phaseTranslate (polar B hψ) f y x * (polar B hψ x (ratRow k n C) : ℂ)) y,
    fourierTransform, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [phaseTranslate, add_sub_cancel_left, polar_left, Circle.coe_mul, he, he, mul_comm
    (pairingCharacter k ψ n (indexEquiv B C) y), ← mul_assoc]
  rfl

/-- Poisson summation on the rational lattice after simultaneously
translating by `y` and modulating by `y B`. -/
theorem shifted_poisson [CompactSpace (AdeleQuotient k)] (hf : f ∈ schwartzBruhat k n)
    (y : RowVector k n) :
    (∑' γ : rowLattice k n, phaseFourier (rectangleMeasure k 1 n) (polar B hψ)
      (phaseTranslate (polar B hψ) f y) γ) =
     ∑' γ : rowLattice k n, phaseTranslate (polar B hψ) f y γ := by
  have hs := modulated_shift hψ hf y (y * (AdelicGL.rational k n B).val)
  rw [← (ratRowEquiv k n).tsum_eq, ← (ratRowEquiv k n).tsum_eq]
  refine Eq.trans ?_ ((indexEquiv B).hasSum_iff.mpr hs).tsum_eq
  exact tsum_congr fun C => shifted_term hψ B y C

include hψ in
theorem integrable_gramFourier [CompactSpace (AdeleQuotient k)] (hf : f ∈ schwartzBruhat k n) :
    Integrable (gramFourier B ψ f) (rectangleMeasure k 1 n) := by
  obtain ⟨hc, hd⟩ := fourierTransform_properties k n ψ hψ hf
  exact (integrable_comp_rightMul_iff k n (AdelicGL.rational k n B) _).mpr
    (integrable_row hc hd)

include hψ in
theorem phase_integral [CompactSpace (AdeleQuotient k)] (hB : B.valᵀ = B.val)
    (hf : f ∈ schwartzBruhat k n) :
    (∫ x, gramFourier B ψ f x * halfPhase B ψ x ∂rectangleMeasure k 1 n) =
      ∫ x, f x * (halfPhase B ψ x)⁻¹ ∂rectangleMeasure k 1 n := by
  have hi := (schwartzBruhat_properties k n hf).2.1
  have : T2Space (Adeles k) := t2Space_adeles k
  have : LocallyCompactSpace (Adeles k) := adeles_locallyCompactSpace k
  have : SecondCountableTopology (Adeles k) := adeles_secondCountableTopology k
  have : T2Space (RowVector k n) := inferInstanceAs (T2Space (Fin 1 → Fin n → Adeles k))
  have : LocallyCompactSpace (RowVector k n) :=
    inferInstanceAs (LocallyCompactSpace (Fin 1 → Fin n → Adeles k))
  have : SecondCountableTopology (RowVector k n) :=
    inferInstanceAs (SecondCountableTopology (Fin 1 → Fin n → Adeles k))
  have he := integral_quadraticPhase_fourier (rectangleMeasure k 1 n)
    (polar B hψ) (phase B hψ) (polar_right hψ B) (polar_left hψ B) (rowLattice k n)
    (phase_add hψ B hB) (phase_lattice hψ B) (isAddFundamentalDomain_rowDomain k n _)
    (continuous_halfPhase hψ B).measurable f hi (integrable_gramFourier hψ B hf)
    (shifted_poisson hψ B hf)
  simp only [Circle.coe_inv] at he
  exact he

end AdelicPhase

open AdelicPhase

theorem adelicPhase : AdelicPhaseStatement.{u} := by
  intro k _ _ _ n B hB ψ hψ f hf
  let : MeasurableSpace (RowVector k n) := borel _
  have : BorelSpace (RowVector k n) := ⟨rfl⟩
  have hi := (schwartzBruhat_properties k n hf).2.1
  have hF := integrable_gramFourier hψ B hf
  have hm := (continuous_halfPhase hψ B).measurable
  have hn (x : RowVector k n) : ‖halfPhase B ψ x‖ = 1 := hψ.2.2.2 _
  refine ⟨hF.mono (hF.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_,
    hi.mono (hi.aestronglyMeasurable.mul hm.inv.aestronglyMeasurable) ?_,
    phase_integral hψ B hB hf⟩
  · exact Filter.Eventually.of_forall fun x => by simp only [norm_mul, hn, mul_one, le_refl]
  · exact Filter.Eventually.of_forall fun x => by
      simp only [norm_mul, norm_inv, hn, inv_one, mul_one, le_refl]

end Langlands.Endoscopy.LieGlobal
