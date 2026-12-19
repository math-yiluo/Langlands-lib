import Langlands.Endoscopy.SU21.Whittaker
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Representation.Shahidi.Induction
import Langlands.Representation.Hecke.TestFunction
import Langlands.Topology.LocallyProfiniteProof
import Langlands.LocalField.NonzeroParameter
import Langlands.LocalField.RingHomContinuity
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.MeasureTheory.Group.Integral

/-! # Uniqueness of the Whittaker functional for the unitary group in three variables

This file proves `Langlands.Endoscopy.SU21.WhittakerStatement`. A section of the induced
representation that vanishes at the identity has compactly supported restriction to the open
Bruhat cell and is a finite combination of right translates of a box section, the section
whose open-cell restriction is the indicator function of a product of compact open subgroups.
This makes such sections Whittaker integrable and shows that every Whittaker form is
proportional to the Whittaker integral on them. The functional itself is the regularized
integral `regularWhittaker` for a fixed shift `u₀` with `ψE u₀ ≠ 1`. -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root Filter
open scoped Topology NNReal

namespace Langlands.Endoscopy.SU21

universe u v

set_option linter.unusedSectionVars false

attribute [local instance] LocalFieldTopology.t2Space

section Algebra

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem gram_mul_gram : gram E * gram E = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, Matrix.mul_apply, Fin.sum_univ_three]

/-- The form identity for rows, `g J ḡᵀ = J`. -/
private theorem row_form (g : group F E) :
    (g.val : Mat) * gram E * conjugateTranspose ι (g.val : Mat) = gram E := by
  have hC : conjugateTranspose ι (g.val : Mat) * gram E * (g.val : Mat) = gram E := g.property.2
  have h1 : (gram E * conjugateTranspose ι (g.val : Mat) * gram E) * (g.val : Mat) = 1 := by
    have h := hC
    simp only [mul_assoc] at h ⊢
    rw [h, gram_mul_gram]
  have h2 := mul_eq_one_comm.mp h1
  calc (g.val : Mat) * gram E * conjugateTranspose ι (g.val : Mat)
      = (g.val : Mat) * gram E * conjugateTranspose ι (g.val : Mat) * (gram E * gram E) := by
        rw [gram_mul_gram, mul_one]
    _ = ((g.val : Mat) * (gram E * conjugateTranspose ι (g.val : Mat) * gram E)) * gram E := by
        simp only [mul_assoc]
    _ = gram E := by rw [h2, one_mul]

/-- The last row `(r₁, r₂, r₃)` of a group element satisfies `r₁ r̄₃ + r₃ r̄₁ = r₂ r̄₂`. -/
private theorem row_identity (g : group F E) :
    (g.val : Mat) 2 0 * σ ((g.val : Mat) 2 2) + (g.val : Mat) 2 2 * σ ((g.val : Mat) 2 0) =
      (g.val : Mat) 2 1 * σ ((g.val : Mat) 2 1) := by
  have h := congrFun (congrFun (row_form g) 2) 2
  simp [gram, conjugateTranspose, Matrix.mul_apply, Fin.sum_univ_three] at h
  linear_combination h

/-- Entries `(0,0)` and `(0,2)` of the form identity for columns. -/
private theorem column_identity (g : group F E) :
    σ ((g.val : Mat) 0 0) * (g.val : Mat) 2 0 - σ ((g.val : Mat) 1 0) * (g.val : Mat) 1 0 +
        σ ((g.val : Mat) 2 0) * (g.val : Mat) 0 0 = 0 ∧
      σ ((g.val : Mat) 0 0) * (g.val : Mat) 2 2 - σ ((g.val : Mat) 1 0) * (g.val : Mat) 1 2 +
        σ ((g.val : Mat) 2 0) * (g.val : Mat) 0 2 = 1 := by
  have hC : conjugateTranspose ι (g.val : Mat) * gram E * (g.val : Mat) = gram E := g.property.2
  have h0 := congrFun (congrFun hC 0) 0
  have h2 := congrFun (congrFun hC 0) 2
  simp [gram, conjugateTranspose, Matrix.mul_apply, Fin.sum_univ_three] at h0 h2
  exact ⟨by linear_combination h0, by linear_combination h2⟩

private theorem val_mul (g h : group F E) :
    ((g * h).val : Mat) = (g.val : Mat) * (h.val : Mat) := rfl

private theorem w_val : ((w F E).val : Mat) = gram E := rfl

private theorem m_val (a : Eˣ) : ((m F E a).val : Mat) =
    !![(a : E), 0, 0; 0, σ a * (a : E)⁻¹, 0; 0, 0, (σ a)⁻¹] := by
  change (diagonal ι a : Mat) = _
  rw [diagonal_val]
  simp

private theorem m_mul (a b : Eˣ) : m F E (a * b) = m F E a * m F E b :=
  Subtype.ext (diagonal_mul ι a b)

private theorem m_inv (a : Eˣ) : m F E a⁻¹ = (m F E a)⁻¹ :=
  Subtype.ext (diagonal_inv ι a)

/-- A group element whose last row is `(0, 0, *)` lies in the Borel subgroup `MN`. -/
private theorem upper_decomp [CharZero E] (x : group F E) (h20 : (x.val : Mat) 2 0 = 0)
    (h21 : (x.val : Mat) 2 1 = 0) :
    ∃ (a : Eˣ) (b : E) (c : TraceZero F E), x = m F E a * n b c := by
  obtain ⟨hC0, hC2⟩ := column_identity x
  rw [h20, map_zero] at hC0 hC2
  have h10 : (x.val : Mat) 1 0 = 0 := by
    have h : σ ((x.val : Mat) 1 0) * (x.val : Mat) 1 0 = 0 := by linear_combination -hC0
    rcases mul_eq_zero.mp h with h | h
    · simpa using h
    · exact h
  rw [h10, map_zero] at hC2
  have hc : σ ((x.val : Mat) 0 0) * (x.val : Mat) 2 2 = 1 := by linear_combination hC2
  have hx00 : (x.val : Mat) 0 0 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hc
    exact zero_ne_one hc
  have hdet : (x.val : Mat) 0 0 * (x.val : Mat) 1 1 * (x.val : Mat) 2 2 = 1 := by
    have h := congrArg Units.val x.property.1
    change (x.val : Mat).det = 1 at h
    rw [Matrix.det_fin_three, h10, h20, h21] at h
    linear_combination h
  have hs00 : σ ((x.val : Mat) 0 0) ≠ 0 := by simpa using hx00
  have h11 : (x.val : Mat) 0 0 * (x.val : Mat) 1 1 = σ ((x.val : Mat) 0 0) := by
    linear_combination σ ((x.val : Mat) 0 0) * hdet - (x.val : Mat) 0 0 * (x.val : Mat) 1 1 * hc
  set a := Units.mk0 _ hx00 with ha
  have hy : IsUpperUnipotent (((m F E a)⁻¹ * x).val : Mat) := by
    rw [← m_inv, val_mul, m_val]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ha, h10, h20, h21]
      · field_simp
      · field_simp
        linear_combination h11
      · linear_combination hc
    · fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ha, h10, h20, h21]
  obtain ⟨b, c, hbc⟩ := (upper_iff _).mp hy
  exact ⟨a, b, c, by rw [hbc, mul_inv_cancel_left]⟩

end Algebra

section Cells

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

private theorem n_zero : n (0 : E) (0 : TraceZero F E) = 1 := by
  apply Subtype.ext
  apply Units.ext
  change ((n (0 : E) (0 : TraceZero F E)).val : Mat) = 1
  rw [n_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivot]

private theorem n_neg (b : E) (c : TraceZero F E) : n b c * n (-b) (-c) = 1 := by
  rw [n_mul]
  have hs : skew F b (-b) = 0 := by
    apply Subtype.ext
    change (b * σ (-b) - σ b * -b) / 2 = 0
    rw [map_neg]
    ring
  rw [hs, add_neg_cancel, add_neg_cancel, add_zero, n_zero]

/-- The last row of `g n(b,c) w`. -/
private theorem translate_row (g : group F E) (b : E) (c : TraceZero F E) :
    ((g * n b c * w F E).val : Mat) 2 0 =
        (g.val : Mat) 2 0 * pivot b c + (g.val : Mat) 2 1 * σ b + (g.val : Mat) 2 2 ∧
      ((g * n b c * w F E).val : Mat) 2 1 = -((g.val : Mat) 2 0 * b + (g.val : Mat) 2 1) := by
  rw [val_mul, val_mul, n_entries, w_val]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_three, gram]

/-- Every element with nonzero lower left entry lies in the open cell `MN w⁻¹ N`, with the
right unipotent coordinates read off from the last row. -/
private theorem bigcell_decomp (g : group F E) (h20 : (g.val : Mat) 2 0 ≠ 0) :
    ∃ (a : Eˣ) (b : E) (c : TraceZero F E), g = m F E a * n b c *
      ((w F E)⁻¹ * n ((g.val : Mat) 2 1 / (g.val : Mat) 2 0)
        (skewPart F ((g.val : Mat) 2 2 / (g.val : Mat) 2 0))) := by
  have hrow := row_identity g
  obtain ⟨β, hβ⟩ : ∃ β, β = (g.val : Mat) 2 1 / (g.val : Mat) 2 0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (g.val : Mat) 2 2 / (g.val : Mat) 2 0 := ⟨_, rfl⟩
  rw [← hβ, ← hz]
  have hβ' : β * (g.val : Mat) 2 0 = (g.val : Mat) 2 1 := by rw [hβ, div_mul_cancel₀ _ h20]
  have hz' : z * (g.val : Mat) 2 0 = (g.val : Mat) 2 2 := by rw [hz, div_mul_cancel₀ _ h20]
  have hσβ : σ β * σ ((g.val : Mat) 2 0) = σ ((g.val : Mat) 2 1) := by rw [← map_mul, hβ']
  have hσz : σ z * σ ((g.val : Mat) 2 0) = σ ((g.val : Mat) 2 2) := by rw [← map_mul, hz']
  have hu : σ ((g.val : Mat) 2 0) ≠ 0 := by simpa using h20
  obtain ⟨hx20, hx21⟩ := translate_row g (-β) (-skewPart F z)
  have hpiv : pivot (-β) (-skewPart F z) = β * σ β / 2 - (z - σ z) / 2 := by
    change -β * σ (-β) / 2 + -((z - σ z) / 2) = _
    rw [map_neg]
    ring
  rw [hpiv, map_neg] at hx20
  have h0 : ((g * n (-β) (-skewPart F z) * w F E).val : Mat) 2 0 = 0 := by
    rw [hx20]
    have key : σ ((g.val : Mat) 2 0) * ((g.val : Mat) 2 0 * (β * σ β / 2 - (z - σ z) / 2) +
        (g.val : Mat) 2 1 * -σ β + (g.val : Mat) 2 2) = 0 := by
      linear_combination (σ ((g.val : Mat) 2 0) * σ β / 2) * hβ' -
        ((g.val : Mat) 2 1 / 2) * hσβ - (σ ((g.val : Mat) 2 0) / 2) * hz' +
        ((g.val : Mat) 2 0 / 2) * hσz + (1 / 2 : E) * hrow
    exact (mul_eq_zero.mp key).resolve_left hu
  have h1 : ((g * n (-β) (-skewPart F z) * w F E).val : Mat) 2 1 = 0 := by
    rw [hx21]
    linear_combination hβ'
  obtain ⟨a, b, c, hx⟩ := upper_decomp _ h0 h1
  refine ⟨a, b, c, ?_⟩
  rw [← hx]
  have hn := n_neg (-β) (-skewPart F z)
  rw [neg_neg, neg_neg] at hn
  simp only [mul_assoc, w_inv]
  rw [← mul_assoc (w F E), show w F E * w F E = 1 from mul_eq_one_iff_eq_inv.mpr (w_inv F E).symm,
    one_mul, hn, mul_one]

/-- Left translation by `m(a) n(b,c)` scales the last row by `σ(a)⁻¹`. -/
private theorem last_row (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E) (j : Fin 3) :
    ((m F E a * n b c * g).val : Mat) 2 j = (σ a)⁻¹ * (g.val : Mat) 2 j := by
  rw [val_mul, val_mul, m_val, n_entries]
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The last row of `w⁻¹ n(b,c)`. -/
private theorem cell_row (b : E) (c : TraceZero F E) :
    (((w F E)⁻¹ * n b c).val : Mat) 2 0 = 1 ∧ (((w F E)⁻¹ * n b c).val : Mat) 2 1 = b ∧
      (((w F E)⁻¹ * n b c).val : Mat) 2 2 = pivot b c := by
  rw [w_inv, val_mul, w_val, n_entries]
  simp [Matrix.mul_apply, Fin.sum_univ_three, gram]

private theorem skewPart_pivot (b : E) (c : TraceZero F E) : skewPart F (pivot b c) = c :=
  congrArg Prod.snd ((chart F E).left_inv (b, c))

end Cells

section Weight

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E]
  (s : ℂ) (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

/-- The normalized character `χ(a) μ(ā/a) |a|^(s+1)` of the induction. -/
private def weight : Eˣ →* ℂˣ :=
  (inducingChar χ μ).toMonoidHom * Shahidi.complexPower (Plancherel.fieldNormUnits E) (s + 1)

private theorem weight_apply (a : Eˣ) : (weight s χ μ a : ℂ) =
    (χ a : ℂ) * (μ ((ratio F a)⁻¹) : ℂ) * TateRecovery.absPower a (s + 1) := by
  let r : ℝ≥0 := Plancherel.fieldNormUnits E a
  have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Plancherel.fieldNormUnits E a).ne_zero
  have hc : inducingChar χ μ a = χ a * μ ((ratio F a)⁻¹) := by
    rw [map_inv]
    rfl
  change ((inducingChar χ μ a : ℂˣ) : ℂ) * ((r : ℝ) : ℂ) ^ (s + 1) =
    (χ a : ℂ) * (μ ((ratio F a)⁻¹) : ℂ) * Complex.exp ((s + 1) * (Real.log (r : ℝ) : ℂ))
  rw [hc, Units.val_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr),
    Complex.ofReal_log r.coe_nonneg, mul_comm (s + 1)]

private theorem weight_locallyConstant :
    IsLocallyConstant (fun a => (weight s χ μ a : ℂ)) := by
  have := LocalFieldTopology.units_locallyCompactSpace E
  have := LocalFieldTopology.units_totallyDisconnectedSpace E
  have : NonarchimedeanGroup Eˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  have hχ := RankinSelberg.isLocallyConstant_of_continuous_complex_character
    (inducingChar χ μ).toMonoidHom (inducingChar χ μ).continuous
  exact hχ.mul ((Plancherel.fieldNormUnits_isLocallyConstant E).comp
    (fun r : ℝ≥0ˣ => (((r : ℝ≥0) : ℝ) : ℂ) ^ (s + 1)))

open Classical in
/-- The weight read off from the lower left entry: `weight(1 / ȳ)` for `y ≠ 0`. -/
private def lw (y : E) : ℂ :=
  if hy : y = 0 then 0 else (weight s χ μ (barUnit ι (Units.mk0 y hy))⁻¹ : ℂ)

private theorem lw_zero : lw s χ μ 0 = 0 := by simp [lw]

private theorem lw_unit (u : Eˣ) : lw s χ μ (u : E) = (weight s χ μ (barUnit ι u)⁻¹ : ℂ) := by
  simp [lw]

private theorem lw_one : lw s χ μ 1 = 1 := by
  rw [← Units.val_one, lw_unit, map_one, inv_one, map_one, Units.val_one]

private theorem lw_scale (a : Eˣ) (y : E) :
    lw s χ μ ((σ a)⁻¹ * y) = (weight s χ μ a : ℂ) * lw s χ μ y := by
  by_cases hy : y = 0
  · rw [hy, mul_zero, lw_zero, mul_zero]
  · set u := Units.mk0 y hy
    have hu : (σ a)⁻¹ * y = (((barUnit ι a)⁻¹ * u : Eˣ) : E) := by simp [u]
    have hw : (barUnit ι ((barUnit ι a)⁻¹ * u))⁻¹ = a * (barUnit ι u)⁻¹ := by
      rw [map_mul, map_inv, barUnit_barUnit, mul_inv, inv_inv]
    rw [hu, lw_unit, hw, map_mul, Units.val_mul, show y = (u : E) from rfl, lw_unit]

variable [CharZero E]

/-- The test section: zero off the open cell, and on it the weight of the lower
left entry times the tensor evaluated at the coordinates read off from the last row. -/
private def sec (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) (g : group F E) : ℂ :=
  lw s χ μ ((g.val : Mat) 2 0) * φ ((g.val : Mat) 2 1 / (g.val : Mat) 2 0) *
    h (skewPart F ((g.val : Mat) 2 2 / (g.val : Mat) 2 0))

variable (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E))

private theorem sec_law (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E) :
    sec s χ μ φ h (m F E a * n b c * g) = (weight s χ μ a : ℂ) * sec s χ μ φ h g := by
  have hσa : (σ a)⁻¹ ≠ 0 := inv_ne_zero (by simp)
  simp only [sec, last_row]
  rw [lw_scale, mul_div_mul_left _ _ hσa, mul_div_mul_left _ _ hσa]
  ring

private theorem sec_cell (b : E) (c : TraceZero F E) :
    cell (sec s χ μ φ h) 1 b c = φ b * h c := by
  unfold cell
  rw [mul_one]
  obtain ⟨h0, h1, h2⟩ := cell_row (F := F) b c
  simp only [sec, h0, h1, h2, div_one, skewPart_pivot, lw_one, one_mul]

end Weight

section Constancy

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E]
  (s : ℂ) (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
  (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E))

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

omit [CharZero E] [ValuativeRel E] [IsNonarchimedeanLocalField E] in
private theorem continuous_entry (i j : Fin 3) :
    Continuous (fun g : group F E => (g.val : Mat) i j) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

omit [CharZero E] in
@[fun_prop]
private theorem continuous_conj : Continuous (σ) :=
  IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearMap

private theorem continuous_skewPart : Continuous (skewPart F : E → TraceZero F E) :=
  ((continuous_id.sub continuous_conj).div_const 2).subtype_mk _

private theorem continuous_pivot :
    Continuous (fun p : E × TraceZero F E => pivot p.1 p.2) := by
  unfold pivot
  fun_prop

/-- On the open cell the lower left entry determines the weight locally. -/
private theorem lw_eventually (u : Eˣ) : ∀ᶠ x in 𝓝 (u : E), lw s χ μ x = lw s χ μ u := by
  have hcont : Continuous (fun v : Eˣ => (barUnit ι v)⁻¹) := (barHom (E := E) F).continuous.inv
  rw [← IsOpenUnits.isOpenEmbedding_unitsVal.map_nhds_eq, eventually_map]
  filter_upwards [hcont.continuousAt.eventually
    ((weight_locallyConstant s χ μ).eventually_eq ((barUnit ι u)⁻¹))] with v hv
  rw [lw_unit, lw_unit]
  exact hv

private theorem sec_eventually_open (g0 : group F E) (h0 : (g0.val : Mat) 2 0 ≠ 0) :
    ∀ᶠ g in 𝓝 g0, sec s χ μ φ h g = sec s χ μ φ h g0 := by
  have t0 := (continuous_entry (F := F) (E := E) 2 0).tendsto g0
  have t1 := (continuous_entry (F := F) (E := E) 2 1).tendsto g0
  have t2 := (continuous_entry (F := F) (E := E) 2 2).tendsto g0
  have hβ : Tendsto (fun g : group F E => (g.val : Mat) 2 1 / (g.val : Mat) 2 0)
      (𝓝 g0) (𝓝 ((g0.val : Mat) 2 1 / (g0.val : Mat) 2 0)) := t1.div t0 h0
  have hz : Tendsto (fun g : group F E => skewPart F ((g.val : Mat) 2 2 / (g.val : Mat) 2 0))
      (𝓝 g0) (𝓝 (skewPart F ((g0.val : Mat) 2 2 / (g0.val : Mat) 2 0))) :=
    (continuous_skewPart.tendsto _).comp (t2.div t0 h0)
  filter_upwards [t0.eventually (lw_eventually s χ μ (Units.mk0 _ h0)),
    hβ.eventually ((SchwartzBruhat.locallyConstant φ).eventually_eq _),
    hz.eventually ((SchwartzBruhat.locallyConstant h).eventually_eq _)] with g e0 e1 e2
  simp only [sec]
  rw [e0, e1, e2]
  rfl

/-- On the open cell the last row is `r₁ (1, β, pivot(β, γ))`. -/
private theorem row_pivot (g : group F E) (h20 : (g.val : Mat) 2 0 ≠ 0) :
    pivot ((g.val : Mat) 2 1 / (g.val : Mat) 2 0)
      (skewPart F ((g.val : Mat) 2 2 / (g.val : Mat) 2 0)) =
      (g.val : Mat) 2 2 / (g.val : Mat) 2 0 := by
  have hrow := row_identity g
  obtain ⟨β, hβ⟩ : ∃ β, β = (g.val : Mat) 2 1 / (g.val : Mat) 2 0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (g.val : Mat) 2 2 / (g.val : Mat) 2 0 := ⟨_, rfl⟩
  rw [← hβ, ← hz]
  have hβ' : β * (g.val : Mat) 2 0 = (g.val : Mat) 2 1 := by rw [hβ, div_mul_cancel₀ _ h20]
  have hz' : z * (g.val : Mat) 2 0 = (g.val : Mat) 2 2 := by rw [hz, div_mul_cancel₀ _ h20]
  have hσβ : σ β * σ ((g.val : Mat) 2 0) = σ ((g.val : Mat) 2 1) := by rw [← map_mul, hβ']
  have hσz : σ z * σ ((g.val : Mat) 2 0) = σ ((g.val : Mat) 2 2) := by rw [← map_mul, hz']
  have hu : σ ((g.val : Mat) 2 0) ≠ 0 := by simpa using h20
  change β * σ β / 2 + (z - σ z) / 2 = z
  have key : ((g.val : Mat) 2 0 * σ ((g.val : Mat) 2 0)) *
      (β * σ β / 2 + (z - σ z) / 2 - z) = 0 := by
    linear_combination (σ ((g.val : Mat) 2 0) * σ β / 2) * hβ' +
      ((g.val : Mat) 2 1 / 2) * hσβ - (σ ((g.val : Mat) 2 0) / 2) * hz' -
      ((g.val : Mat) 2 0 / 2) * hσz - (1 / 2 : E) * hrow
  linear_combination (mul_eq_zero.mp key).resolve_left (mul_ne_zero h20 hu)

/-- Where the section is nonzero, the last row lies over the support of the tensor. -/
private theorem sec_ne_zero (g : group F E) (hg : sec s χ μ φ h g ≠ 0) :
    ∃ b ∈ tsupport (φ : E → ℂ), ∃ c ∈ tsupport (h : TraceZero F E → ℂ),
      (g.val : Mat) 2 1 = (g.val : Mat) 2 0 * b ∧
        (g.val : Mat) 2 2 = (g.val : Mat) 2 0 * pivot b c := by
  have h20 : (g.val : Mat) 2 0 ≠ 0 := by
    intro h0
    apply hg
    simp only [sec, h0, lw_zero, zero_mul]
  simp only [sec] at hg
  obtain ⟨hg', hh⟩ := mul_ne_zero_iff.mp hg
  obtain ⟨-, hφ⟩ := mul_ne_zero_iff.mp hg'
  refine ⟨_, subset_tsupport _ hφ, _, subset_tsupport _ hh,
    (mul_div_cancel₀ _ h20).symm, ?_⟩
  rw [row_pivot g h20, mul_div_cancel₀ _ h20]

private theorem sec_locallyConstant : IsLocallyConstant (sec s χ μ φ h) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g0
  by_cases h0 : (g0.val : Mat) 2 0 = 0
  · let C : Set (E × E) := (fun p : E × TraceZero F E => (p.1, pivot p.1 p.2)) ''
      (tsupport (φ : E → ℂ) ×ˢ tsupport (h : TraceZero F E → ℂ))
    have hC : IsCompact C :=
      ((SchwartzBruhat.hasCompactSupport φ).isCompact.prod
        (SchwartzBruhat.hasCompactSupport h).isCompact).image
        (continuous_fst.prodMk continuous_pivot)
    have := isCompact_iff_compactSpace.mp hC
    let S : Set (group F E × C) := {p | (p.1.val : Mat) 2 1 = (p.1.val : Mat) 2 0 * p.2.val.1 ∧
      (p.1.val : Mat) 2 2 = (p.1.val : Mat) 2 0 * p.2.val.2}
    have hS : IsClosed S := by
      have hc := fun i j => (continuous_entry (F := F) (E := E) i j).comp
        (continuous_fst (X := group F E) (Y := C))
      have h1 : Continuous (fun p : group F E × C => p.2.val.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      have h2 : Continuous (fun p : group F E × C => p.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      exact (isClosed_eq (hc 2 1) ((hc 2 0).mul h1)).inter
        (isClosed_eq (hc 2 2) ((hc 2 0).mul h2))
    have hT : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ hS
    have hg0 : g0 ∉ Prod.fst '' S := by
      rintro ⟨⟨g, z⟩, ⟨h1, h2⟩, rfl⟩
      rw [h0, zero_mul] at h1 h2
      have hd := congrArg Units.val g.property.1
      change (g.val : Mat).det = 1 at hd
      rw [Matrix.det_fin_three, h0, h1, h2] at hd
      simp at hd
    have hz : sec s χ μ φ h g0 = 0 := by simp only [sec, h0, lw_zero, zero_mul]
    filter_upwards [hT.isOpen_compl.mem_nhds hg0] with g hg
    rw [hz]
    by_contra hne
    obtain ⟨b, hb, c, hc, h1, h2⟩ := sec_ne_zero s χ μ φ h g hne
    exact hg ⟨⟨g, ⟨(b, pivot b c), ⟨(b, c), ⟨hb, hc⟩, rfl⟩⟩⟩, ⟨h1, h2⟩, rfl⟩
  · exact sec_eventually_open s χ μ φ h g0 h0

private theorem sec_mem : sec s χ μ φ h ∈ induced s χ μ :=
  ⟨sec_locallyConstant s χ μ φ h, fun a b c g => by rw [sec_law, weight_apply]⟩

end Constancy

section Uniqueness

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E]
  (s : ℂ) (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)

local notation "σ" => conjugation F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

private theorem n_inv (b : E) (c : TraceZero F E) : (n b c)⁻¹ = n (-b) (-c) :=
  (eq_inv_of_mul_eq_one_right (n_neg b c)).symm

private theorem continuous_n : Continuous (fun x : E => n x (0 : TraceZero F E)) := by
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun x : E => ((n x (0 : TraceZero F E)).val : Mat))
    simp_rw [n_entries]
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pivot] <;> fun_prop
  · change Continuous (fun x : E => (((n x (0 : TraceZero F E))⁻¹).val : Mat))
    simp_rw [n_inv, neg_zero, n_entries]
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pivot] <;> fun_prop

private theorem w_mul_w : w F E * w F E = 1 :=
  mul_eq_one_iff_eq_inv.mpr (w_inv F E).symm

/-- The lower left entry of `w n(x, 0) w`. -/
private theorem conj_entry (x : E) :
    ((w F E * n x (0 : TraceZero F E) * w F E).val : Mat) 2 0 = pivot x (0 : TraceZero F E) := by
  rw [val_mul, val_mul, w_val, n_entries]
  simp [Matrix.mul_apply, Fin.sum_univ_three, gram]

/-- A function in the induced space whose restriction to the open cell vanishes is zero. -/
private theorem eq_zero_of_cell (f : group F E → ℂ) (hf : f ∈ induced s χ μ)
    (hc : ∀ b c, cell f 1 b c = 0) : f = 0 := by
  have hopen : ∀ g : group F E, (g.val : Mat) 2 0 ≠ 0 → f g = 0 := by
    intro g h20
    obtain ⟨a, b, c, hg⟩ := bigcell_decomp g h20
    rw [hg, hf.2]
    have hz := hc ((g.val : Mat) 2 1 / (g.val : Mat) 2 0)
      (skewPart F ((g.val : Mat) 2 2 / (g.val : Mat) 2 0))
    unfold cell at hz
    rw [mul_one] at hz
    rw [hz, mul_zero]
  have h1 : f 1 = 0 := by
    have hk : Continuous (fun x : E => w F E * n x (0 : TraceZero F E) * w F E) :=
      (continuous_const.mul continuous_n).mul continuous_const
    have hk0 : w F E * n (0 : E) (0 : TraceZero F E) * w F E = 1 := by
      rw [n_zero, mul_one, w_mul_w]
    have ht : Tendsto (fun x : E => w F E * n x (0 : TraceZero F E) * w F E) (𝓝 0) (𝓝 1) := by
      simpa only [hk0] using hk.tendsto (0 : E)
    obtain ⟨t, ht0, htU⟩ := LocalField.exists_nonzero_mem_of_mem_nhds_zero E
      (ht.eventually (hf.1.eventually_eq 1))
    rw [← show f (w F E * n t (0 : TraceZero F E) * w F E) = f 1 from htU]
    apply hopen
    rw [conj_entry]
    exact pivot_ne_zero (Units.mk0 t ht0) 0
  funext g
  by_cases h20 : (g.val : Mat) 2 0 = 0
  · have hrow := row_identity g
    simp only [h20, map_zero, zero_mul, mul_zero, add_zero] at hrow
    have h21 : (g.val : Mat) 2 1 = 0 := by
      rcases mul_eq_zero.mp hrow.symm with h | h
      · exact h
      · simpa using h
    obtain ⟨a, b, c, hg⟩ := upper_decomp g h20 h21
    rw [hg, ← mul_one (m F E a * n b c), hf.2, h1, mul_zero, Pi.zero_apply]
  · rw [hopen g h20, Pi.zero_apply]

end Uniqueness

section Factorization

private theorem lower_eq_product {K : Type v} [Field K] (x u a d : K)
    (ha : a ≠ 0) (hd : d ≠ 0) (h : a + d = x * u) :
    !![1, 0, 0; -u, 1, 0; a, -x, 1] =
      !![d⁻¹, -a⁻¹ * x, 1; 0, a⁻¹ * d, -u; 0, 0, a] * gram K *
        !![1, -x / a, a⁻¹; 0, 1, -u / d; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> first | ring1 | linear_combination h | linear_combination -h

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

private theorem central_coordinate (y : TraceZero F E) (a : Eˣ) :
    (skewPart F (-y.val / ((a : E) * σ (a : E)))).val =
      -y.val / ((a : E) * σ (a : E)) := by
  simp only [skewPart, map_div₀, map_neg, bar_traceZero, neg_neg, map_mul,
    conjugation_involutive F E (a : E)]
  rw [mul_comm (σ (a : E))]
  ring

private theorem bar_pivot (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    σ (a : E) = x * σ x / 2 - y.val := by
  rw [ha, pivot, map_add, map_div₀, map_mul, map_ofNat, conjugation_involutive F E x,
    bar_traceZero]
  ring

private theorem upper_factor (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    ((m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) =
      !![(σ (a : E))⁻¹, -(a : E)⁻¹ * x, 1;
        0, (a : E)⁻¹ * σ (a : E), -σ x; 0, 0, (a : E)] := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  have hb : σ (-x * σ (a : E) / (a : E)) = -σ x * (a : E) / σ (a : E) := by
    rw [map_div₀, map_mul, map_neg, conjugation_involutive F E (a : E)]
  have hp : pivot (-x * σ (a : E) / (a : E)) (-y) = σ (a : E) := by
    rw [pivot, hb, AddSubgroup.coe_neg]
    apply Eq.trans _ (bar_pivot x y a ha).symm
    field_simp
    ring
  change (diagonal ι (barUnit ι a)⁻¹ : Mat) *
    ((n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) = _
  rw [diagonal_val, n_entries, hp, hb]
  simp only [map_inv, barUnit_barUnit, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    barUnit_val, fieldInvolution_bar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

private theorem right_pivot (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    pivot (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) = (a : E)⁻¹ := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  rw [pivot, central_coordinate, map_div₀, map_neg]
  field_simp
  linear_combination -2 * bar_pivot x y a ha

/-- The open cell factorization `w⁻¹ n(x, y) w⁻¹ = m n w⁻¹ n(-x/a, ·)` with `a = pivot x y`. -/
private theorem factorization (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    (w F E)⁻¹ * n x y * (w F E)⁻¹ =
      m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y) * (w F E)⁻¹ *
        n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) := by
  apply Subtype.ext
  apply Units.ext
  change (oppositeEmbedding ι (parameter x y) : Mat) =
    ((m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) * gram E *
      ((n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E))))).val : Mat)
  rw [oppositeEmbedding_val, upper_factor x y a ha, n_entries, right_pivot x y a ha,
    map_div₀, map_neg]
  change !![1, 0, 0; -σ x, 1, 0; pivot x y, -x, 1] = _
  rw [← ha]
  apply lower_eq_product x (σ x) (a : E) (σ (a : E)) a.ne_zero (barUnit ι a).ne_zero
  rw [ha]
  exact (parameter x y).equation

end Factorization

section Translation

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E]
  {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

local notation "σ" => conjugation F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

private theorem m_one : m F E 1 = 1 := by
  have h := m_mul (F := F) (E := E) 1 1
  rw [mul_one] at h
  exact mul_eq_left.mp h.symm

private theorem skew_val (b d : E) : (skew F b d).val = (b * σ d - σ b * d) / 2 := rfl

private theorem skew_zero_left (d : E) : skew F 0 d = 0 := by
  apply Subtype.ext
  rw [skew_val]
  simp

private theorem skew_self (b : E) : skew F b b = 0 := by
  apply Subtype.ext
  rw [skew_val]
  simp only [ZeroMemClass.coe_zero]
  ring

private theorem skew_add_left (b b' d : E) : skew F (b + b') d = skew F b d + skew F b' d := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add, skew_val, skew_val, skew_val, map_add]
  ring

/-- Functions in the induced space are left invariant under the unipotent radical. -/
private theorem left_n {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E) (c : TraceZero F E)
    (g : group F E) : f (n b c * g) = f g := by
  have h := hf.2 1 b c g
  rw [m_one, one_mul, ← weight_apply s χ μ 1, map_one, Units.val_one, one_mul] at h
  exact h

private theorem rightN_mem {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E)
    (c : TraceZero F E) : rightN b c f ∈ induced s χ μ := by
  refine ⟨hf.1.comp_continuous (continuous_id.mul continuous_const), fun a d e g => ?_⟩
  change f (m F E a * n d e * g * n b c) = _ * f (g * n b c)
  rw [mul_assoc (m F E a * n d e), hf.2]

private theorem rightN_one {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E)
    (c : TraceZero F E) : rightN b c f 1 = f 1 := by
  change f (1 * n b c) = f 1
  rw [one_mul, ← mul_one (n b c), left_n hf]

private theorem rightN_rightN (f : group F E → ℂ) (b d : E) (c e : TraceZero F E) :
    rightN d e (rightN b c f) = rightN (d + b) (e + c + skew F d b) f := by
  funext g
  change f (g * n d e * n b c) = f (g * n (d + b) (e + c + skew F d b))
  rw [mul_assoc, n_mul]

/-- Two unipotent translations commute up to a central translation. -/
private theorem rightN_swap (f : group F E → ℂ) (b d : E) (c e : TraceZero F E) :
    rightN b c (rightN d e f) =
      rightN 0 (skew F b d - skew F d b) (rightN d e (rightN b c f)) := by
  have h : n b c * n d e = n 0 (skew F b d - skew F d b) * n d e * n b c := by
    rw [n_mul, n_mul, n_mul]
    simp only [skew_zero_left, zero_add, add_zero]
    congr 1
    · abel
    · abel
  funext g
  change f (g * n b c * n d e) = f (g * n 0 (skew F b d - skew F d b) * n d e * n b c)
  simp only [mul_assoc, h]

private theorem cell_rightN (f : group F E → ℂ) (d : E) (e : TraceZero F E) (b : E)
    (c : TraceZero F E) :
    cell (rightN d e f) 1 b c = cell f 1 (b + d) (c + e + skew F b d) := by
  change f ((w F E)⁻¹ * n b c * 1 * n d e) = f ((w F E)⁻¹ * n (b + d) (c + e + skew F b d) * 1)
  rw [mul_one, mul_one, mul_assoc, n_mul]

private theorem continuous_n2 : Continuous (fun p : E × TraceZero F E => n p.1 p.2) := by
  have hp := continuous_pivot (F := F) (E := E)
  have hσ := continuous_conj (F := F) (E := E)
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun p : E × TraceZero F E => ((n p.1 p.2).val : Mat))
    simp_rw [n_entries]
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · change Continuous (fun p : E × TraceZero F E => (((n p.1 p.2)⁻¹).val : Mat))
    simp_rw [n_inv, n_entries]
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      fun_prop

end Translation

section Support

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E]
  {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

open ValuativeRel

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E

private theorem valuation_conj_le_one {t : E} (h : valuation E t ≤ 1) :
    valuation E (σ t) ≤ 1 :=
  LocalFieldRingHom.valuation_le_one_of_map (conjugation F E : E →+* E)
    (by rwa [show (conjugation F E : E →+* E) (σ t) = t from conjugation_involutive F E t])

/-- The Galois conjugation preserves the valuation. -/
private theorem valuation_conj (z : E) : valuation E (σ z) = valuation E z := by
  by_cases hz : z = 0
  · simp [hz]
  have hσz : σ z ≠ 0 := by
    intro h
    apply hz
    rw [← conjugation_involutive F E z, h, map_zero]
  have hiff : valuation E (σ z / z) ≤ 1 ↔ valuation E (σ (σ z / z)) ≤ 1 :=
    ⟨valuation_conj_le_one, fun h => by
      have h' := valuation_conj_le_one (F := F) h
      rwa [conjugation_involutive F E] at h'⟩
  have hz' : 0 < valuation E z := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz)
  have hσz' : 0 < valuation E (σ z) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hσz)
  rw [show σ (σ z / z) = z / σ z by rw [map_div₀, conjugation_involutive F E z]] at hiff
  rw [map_div₀, map_div₀, div_le_one₀ hz', div_le_one₀ hσz'] at hiff
  rcases le_total (valuation E (σ z)) (valuation E z) with h | h
  · exact le_antisymm h (hiff.mp h)
  · exact le_antisymm (hiff.mpr h) h

private theorem valuation_two_le_one : valuation E (2 : E) ≤ 1 := by
  have h := (valuation E).map_add (1 : E) 1
  rwa [one_add_one_eq_two, map_one, max_self] at h

private theorem sq_le_pivot (x : E) (y : TraceZero F E) :
    valuation E x * valuation E x ≤ valuation E (pivot x y) := by
  have heq : pivot x y + σ (pivot x y) = x * σ x := (parameter x y).equation
  have h := (valuation E).map_add (pivot x y) (σ (pivot x y))
  rwa [heq, map_mul, valuation_conj, valuation_conj, max_self] at h

private theorem two_mul_le_pivot (x : E) (y : TraceZero F E) :
    valuation E (2 : E) * valuation E y.val ≤ valuation E (pivot x y) := by
  have heq : pivot x y - σ (pivot x y) = 2 * y.val := by
    simp only [pivot, map_add, map_div₀, map_mul, map_ofNat, conjugation_involutive F E x,
      bar_traceZero]
    ring
  have h := (valuation E).map_sub (pivot x y) (σ (pivot x y))
  rwa [heq, map_mul, valuation_conj, max_self] at h

private theorem le_one_of_mul_le_self {A b : ValueGroupWithZero E} (hb : b ≠ 0)
    (h : A * b ≤ b) : A ≤ 1 := by
  have h' := mul_le_mul' h (le_refl b⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hb, mul_one] at h'

private theorem le_inv_of_mul_le_one {d z : ValueGroupWithZero E} (hd : d ≠ 0)
    (h : d * z ≤ 1) : z ≤ d⁻¹ := by
  have h' := mul_le_mul' (le_refl d⁻¹) h
  rwa [← mul_assoc, inv_mul_cancel₀ hd, one_mul, mul_one] at h'

/-- Near the identity, `w n(ξ, η) w` lies in the neighbourhood where `k` is constant. -/
private theorem exists_ell_eq (k : group F E → ℂ) (hk : k ∈ induced s χ μ) :
    ∃ γ : ValueGroupWithZero E, γ ≠ 0 ∧ γ ≤ 1 ∧ ∀ (ξ : E) (η : TraceZero F E),
      valuation E ξ < γ → valuation E η.val < γ → k (w F E * n ξ η * w F E) = k 1 := by
  have ht : Tendsto (fun p : E × TraceZero F E => w F E * n p.1 p.2 * w F E)
      (𝓝 ((0 : E), (0 : TraceZero F E))) (𝓝 1) := by
    have hc : Continuous (fun p : E × TraceZero F E => w F E * n p.1 p.2 * w F E) :=
      (continuous_const.mul continuous_n2).mul continuous_const
    have h := hc.tendsto ((0 : E), (0 : TraceZero F E))
    simpa only [n_zero, mul_one, w_mul_w] using h
  have hev := ht.eventually (hk.1.eventually_eq 1)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := hev
  rw [nhds_subtype_eq_comap, Filter.eventually_comap, ZeroMemClass.coe_zero] at hpb
  obtain ⟨γ1, -, hγ1⟩ := (IsValuativeTopology.hasBasis_nhds_zero E).eventually_iff.mp hpa
  obtain ⟨γ2, -, hγ2⟩ := (IsValuativeTopology.hasBasis_nhds_zero E).eventually_iff.mp hpb
  have h12 : min (γ1 : ValueGroupWithZero E) γ2 ≠ 0 := by
    rcases min_choice (γ1 : ValueGroupWithZero E) γ2 with h | h <;> rw [h] <;>
      exact Units.ne_zero _
  refine ⟨min (min (γ1 : ValueGroupWithZero E) γ2) 1, ?_, min_le_right _ _,
    fun ξ η hξ hη => ?_⟩
  · rcases min_choice (min (γ1 : ValueGroupWithZero E) γ2) 1 with h | h <;> rw [h]
    · exact h12
    · exact one_ne_zero
  · have hξ' : valuation E ξ < γ1 :=
      lt_of_lt_of_le hξ (le_trans (min_le_left _ _) (min_le_left _ _))
    have hη' : valuation E η.val < γ2 :=
      lt_of_lt_of_le hη (le_trans (min_le_left _ _) (min_le_right _ _))
    exact hp (hγ1 hξ') (hγ2 hη' η rfl)

private theorem cell_eq_zero_of_small {k : group F E → ℂ} (hk : k ∈ induced s χ μ)
    (hk1 : k 1 = 0) {γ : ValueGroupWithZero E}
    (hγ : ∀ (ξ : E) (η : TraceZero F E), valuation E ξ < γ → valuation E η.val < γ →
      k (w F E * n ξ η * w F E) = k 1)
    (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y)
    (hξ : valuation E (-x / (a : E)) < γ)
    (hη : valuation E (-y.val / ((a : E) * σ (a : E))) < γ) :
    cell k 1 x y = 0 := by
  have hf := factorization x y a ha
  rw [w_inv] at hf
  have hg : (w F E)⁻¹ * n x y * 1 =
      m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y) *
        (w F E * n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) * w F E) := by
    rw [w_inv, mul_one]
    calc w F E * n x y = w F E * n x y * w F E * w F E := by
          rw [mul_assoc (w F E * n x y), w_mul_w, mul_one]
      _ = _ := by rw [hf]; simp only [mul_assoc]
  unfold cell
  rw [hg, hk.2, hγ _ _ hξ (by rw [central_coordinate]; exact hη), hk1, mul_zero]

/-- A bound for the open cell coordinates of the support. -/
private theorem cell_bound {k : group F E → ℂ} (hk : k ∈ induced s χ μ) (hk1 : k 1 = 0) :
    ∃ d : ValueGroupWithZero E, d ≠ 0 ∧ ∀ (x : E) (y : TraceZero F E), cell k 1 x y ≠ 0 →
      d * valuation E x ≤ 1 ∧ d * valuation E y.val ≤ 1 := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_ell_eq k hk
  have h2 : valuation E (2 : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h21 := valuation_two_le_one (E := E)
  have hc1 : γ * γ * valuation E (2 : E) ≤ 1 := mul_le_one' (mul_le_one' hγ1 hγ1) h21
  refine ⟨γ * γ * valuation E (2 : E) * valuation E (2 : E),
    mul_ne_zero (mul_ne_zero (mul_ne_zero hγ0 hγ0) h2) h2, fun x y hxy => ?_⟩
  have hca : γ * γ * valuation E (2 : E) * valuation E (pivot x y) ≤ 1 := by
    by_cases ha0 : pivot x y = 0
    · rw [ha0, map_zero, mul_zero]
      exact zero_le_one' _
    have hva : valuation E (pivot x y) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
    have hσa : valuation E (σ (pivot x y)) = valuation E (pivot x y) := valuation_conj _
    by_contra hcon
    apply hxy
    refine cell_eq_zero_of_small hk hk1 hγ x y (Units.mk0 (pivot x y) ha0) rfl ?_ ?_
    · by_contra h
      push Not at h
      apply hcon
      rw [Units.val_mk0, map_div₀, Valuation.map_neg] at h
      have h' := mul_le_mul' h (le_refl (valuation E (pivot x y)))
      rw [div_mul_cancel₀ _ hva] at h'
      have h'' := le_trans (mul_le_mul' h' h') (sq_le_pivot x y)
      have h3 : γ * γ * valuation E (pivot x y) ≤ 1 := by
        apply le_one_of_mul_le_self hva
        calc γ * γ * valuation E (pivot x y) * valuation E (pivot x y)
            = γ * valuation E (pivot x y) * (γ * valuation E (pivot x y)) := by ac_rfl
          _ ≤ _ := h''
      calc γ * γ * valuation E (2 : E) * valuation E (pivot x y)
          = valuation E (2 : E) * (γ * γ * valuation E (pivot x y)) := by ac_rfl
        _ ≤ 1 := mul_le_one' h21 h3
    · by_contra h
      push Not at h
      apply hcon
      rw [Units.val_mk0, map_div₀, Valuation.map_neg, map_mul, hσa] at h
      have h' := mul_le_mul' h
        (le_refl (valuation E (pivot x y) * valuation E (pivot x y)))
      rw [div_mul_cancel₀ _ (mul_ne_zero hva hva)] at h'
      have h'' := le_trans (mul_le_mul' (le_refl (valuation E (2 : E))) h')
        (two_mul_le_pivot x y)
      have h3 : γ * valuation E (2 : E) * valuation E (pivot x y) ≤ 1 := by
        apply le_one_of_mul_le_self hva
        calc γ * valuation E (2 : E) * valuation E (pivot x y) * valuation E (pivot x y)
            = valuation E (2 : E) *
                (γ * (valuation E (pivot x y) * valuation E (pivot x y))) := by ac_rfl
          _ ≤ _ := h''
      calc γ * γ * valuation E (2 : E) * valuation E (pivot x y)
          = γ * (γ * valuation E (2 : E) * valuation E (pivot x y)) := by ac_rfl
        _ ≤ 1 := mul_le_one' hγ1 h3
  constructor
  · rcases le_total (valuation E x) 1 with hx | hx
    · exact mul_le_one' (mul_le_one' hc1 h21) hx
    · calc γ * γ * valuation E (2 : E) * valuation E (2 : E) * valuation E x
          = γ * γ * valuation E (2 : E) * (valuation E (2 : E) * valuation E x) := by ac_rfl
        _ ≤ γ * γ * valuation E (2 : E) * (1 * (valuation E x * valuation E x)) :=
            mul_le_mul' le_rfl (mul_le_mul' h21 (le_mul_of_one_le_right' hx))
        _ ≤ γ * γ * valuation E (2 : E) * valuation E (pivot x y) := by
            rw [one_mul]
            exact mul_le_mul' le_rfl (sq_le_pivot x y)
        _ ≤ 1 := hca
  · calc γ * γ * valuation E (2 : E) * valuation E (2 : E) * valuation E y.val
        = γ * γ * valuation E (2 : E) * (valuation E (2 : E) * valuation E y.val) := by ac_rfl
      _ ≤ γ * γ * valuation E (2 : E) * valuation E (pivot x y) :=
          mul_le_mul' le_rfl (two_mul_le_pivot x y)
      _ ≤ 1 := hca

private theorem isClosed_traceZero :
    IsClosed ((Parameters.traceZero (fieldInvolution F E) : AddSubgroup E) : Set E) := by
  show IsClosed {x : E | x + σ x = 0}
  exact isClosed_eq (continuous_id.add continuous_conj) continuous_const

private theorem isCompact_traceZero_ball (r : ValueGroupWithZero E) :
    IsCompact {y : TraceZero F E | valuation E y.val ≤ r} :=
  (isClosed_traceZero (F := F)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (IsNonarchimedeanLocalField.isCompact_closedBall E r)

/-- If `k(1) = 0`, the restriction of `k` to the open cell has compact support. -/
private theorem cell_hasCompactSupport {k : group F E → ℂ} (hk : k ∈ induced s χ μ)
    (hk1 : k 1 = 0) : HasCompactSupport (Function.uncurry (cell k 1)) := by
  obtain ⟨d, hd0, hd⟩ := cell_bound hk hk1
  apply HasCompactSupport.intro ((IsNonarchimedeanLocalField.isCompact_closedBall E d⁻¹).prod
    (isCompact_traceZero_ball (F := F) d⁻¹))
  intro p hp
  by_contra hne
  apply hp
  obtain ⟨h1, h2⟩ := hd p.1 p.2 hne
  exact ⟨le_inv_of_mul_le_one hd0 h1, le_inv_of_mul_le_one hd0 h2⟩

end Support

section Integrals

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E] [MeasurableSpace E] [BorelSpace E]
  (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
  (dy : AdditiveHaarMeasure (TraceZero F E))

private theorem psi_shift (b d : E) :
    ψE.complex (-b) = ψE.complex (-(b + d)) * ψE.complex d := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  abel

/-- The inner integral of a right translate. -/
private theorem inner_rightN (f : group F E → ℂ) (d : E) (e : TraceZero F E) (b : E) :
    ∫ c, cell (rightN d e f) 1 b c * ψE.complex (-b) ∂dy.measure =
      (∫ c, cell f 1 (b + d) c * ψE.complex (-(b + d)) ∂dy.measure) * ψE.complex d := by
  simp_rw [cell_rightN, add_assoc, psi_shift ψE b d, ← mul_assoc]
  rw [integral_mul_const]
  congr 1
  exact integral_add_right_eq_self (fun c => cell f 1 (b + d) c * ψE.complex (-(b + d)))
    (e + skew F b d)

private theorem whittaker_rightN (f : group F E → ℂ) (d : E) (e : TraceZero F E) :
    whittaker ψE dx dy (rightN d e f) = ψE.complex d * whittaker ψE dx dy f := by
  unfold whittaker
  simp_rw [inner_rightN ψE dy f d e]
  rw [integral_mul_const, mul_comm]
  congr 1
  exact integral_add_right_eq_self (fun b => ∫ c, cell f 1 b c * ψE.complex (-b) ∂dy.measure) d

private theorem inner_smul (z : ℂ) (f : group F E → ℂ) (b : E) :
    ∫ c, cell (z • f) 1 b c * ψE.complex (-b) ∂dy.measure =
      z * ∫ c, cell f 1 b c * ψE.complex (-b) ∂dy.measure := by
  rw [← integral_const_mul]
  congr 1
  funext c
  simp only [cell, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem whittaker_smul (z : ℂ) (f : group F E → ℂ) :
    whittaker ψE dx dy (z • f) = z * whittaker ψE dx dy f := by
  unfold whittaker
  simp_rw [inner_smul ψE dy z f]
  exact integral_const_mul _ _

private theorem whittaker_zero : whittaker ψE dx dy (0 : group F E → ℂ) = 0 := by
  have h := whittaker_smul ψE dx dy 0 (0 : group F E → ℂ)
  rwa [zero_smul, zero_mul] at h

private theorem integrable_rightN {f : group F E → ℂ} (hf : WhittakerIntegrable ψE dx dy f)
    (d : E) (e : TraceZero F E) : WhittakerIntegrable ψE dx dy (rightN d e f) := by
  refine ⟨fun b => ?_, ?_⟩
  · have h := (hf.1 (b + d)).comp_add_right (e + skew F b d)
    refine h.congr (Filter.Eventually.of_forall fun c => ?_)
    simp only [cell_rightN, add_assoc]
  · simp_rw [inner_rightN ψE dy f d e]
    exact (hf.2.comp_add_right d).mul_const _

private theorem integrable_smul {f : group F E → ℂ} (hf : WhittakerIntegrable ψE dx dy f)
    (z : ℂ) : WhittakerIntegrable ψE dx dy (z • f) := by
  refine ⟨fun b => ?_, ?_⟩
  · refine ((hf.1 b).const_mul z).congr (Filter.Eventually.of_forall fun c => ?_)
    simp only [cell, Pi.smul_apply, smul_eq_mul]
  · simp_rw [inner_smul ψE dy z f]
    exact hf.2.const_mul z

private theorem integrable_add {f g : group F E → ℂ} (hf : WhittakerIntegrable ψE dx dy f)
    (hg : WhittakerIntegrable ψE dx dy g) :
    WhittakerIntegrable ψE dx dy (f + g) ∧
      whittaker ψE dx dy (f + g) = whittaker ψE dx dy f + whittaker ψE dx dy g := by
  have hin : ∀ b, ∫ c, cell (f + g) 1 b c * ψE.complex (-b) ∂dy.measure =
      (∫ c, cell f 1 b c * ψE.complex (-b) ∂dy.measure) +
        ∫ c, cell g 1 b c * ψE.complex (-b) ∂dy.measure := by
    intro b
    rw [← integral_add ((hf.1 b).mul_const _) ((hg.1 b).mul_const _)]
    congr 1
    funext c
    simp only [cell, Pi.add_apply, add_mul]
  refine ⟨⟨fun b => ?_, ?_⟩, ?_⟩
  · refine ((hf.1 b).add (hg.1 b)).congr (Filter.Eventually.of_forall fun c => ?_)
    simp only [cell, Pi.add_apply]
  · simp_rw [hin]
    exact hf.2.add hg.2
  · unfold whittaker
    simp_rw [hin]
    exact integral_add hf.2 hg.2

private theorem integrable_zero' : WhittakerIntegrable ψE dx dy (0 : group F E → ℂ) := by
  refine ⟨fun b => ?_, ?_⟩
  · refine (integrable_zero (TraceZero F E) ℂ dy.measure).congr
      (Filter.Eventually.of_forall fun c => ?_)
    simp only [cell, Pi.zero_apply]
  · refine (integrable_zero E ℂ dx.measure).congr (Filter.Eventually.of_forall fun b => ?_)
    simp only [cell, Pi.zero_apply, zero_mul, integral_zero]

private theorem integrable_schwartzBruhat {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] (φ : SchwartzBruhat X) :
    Integrable (φ : X → ℂ) ν :=
  φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2

/-- The Whittaker integral of a section with tensor restriction `φ ⊗ h` on the open cell. -/
private theorem sec_whittaker (s : ℂ) (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) :
    WhittakerIntegrable ψE dx dy (sec s χ μ φ h) ∧
      whittaker ψE dx dy (sec s χ μ φ h) =
        (∫ b, φ b * ψE.complex (-b) ∂dx.measure) * ∫ c, h c ∂dy.measure := by
  have hin : ∀ b, ∫ c, cell (sec s χ μ φ h) 1 b c * ψE.complex (-b) ∂dy.measure =
      φ b * ψE.complex (-b) * ∫ c, h c ∂dy.measure := by
    intro b
    simp_rw [sec_cell]
    rw [← integral_const_mul]
    congr 1
    funext c
    ring
  have hφψ : Integrable (fun b => φ b * ψE.complex (-b)) dx.measure :=
    (φ.2.1.continuous.mul (ψE.continuous_complex.comp continuous_neg)).integrable_of_hasCompactSupport
      φ.2.2.mul_right
  refine ⟨⟨fun b => ?_, ?_⟩, ?_⟩
  · refine ((integrable_schwartzBruhat dy.measure h).const_mul (φ b)).congr
      (Filter.Eventually.of_forall fun c => ?_)
    simp only [sec_cell]
  · simp_rw [hin]
    exact hφψ.mul_const _
  · unfold whittaker
    simp_rw [hin]
    exact integral_mul_const _ _

end Integrals

section Decomposition

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E] [MeasurableSpace E] [BorelSpace E]
  (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
  (dy : AdditiveHaarMeasure (TraceZero F E))
  {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

local notation "σ" => conjugation F E

/-- A locally constant function with compact support is invariant under all small
translations. -/
private theorem invariant_near_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {G : X → ℂ} (hG : IsLocallyConstant G)
    (hc : HasCompactSupport G) : ∀ᶠ x in 𝓝 (0 : X), ∀ y, G (y + x) = G y := by
  have h : ∀ᶠ x in 𝓝 (0 : X), ∀ y ∈ tsupport G, G (y + x) = G y := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro y _
    have hm := (hG.comp_continuous (continuous_snd.add continuous_fst)).eventually_eq
      ((0 : X), y)
    have hy := (hG.comp_continuous continuous_snd).eventually_eq ((0 : X), y)
    filter_upwards [hm, hy] with p hp hpy
    simp only [Function.comp_apply, Pi.add_apply, add_zero] at hp hpy
    exact hp.trans hpy.symm
  have hneg : Tendsto (fun x : X => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : X))
  have hi : ∀ᶠ x in 𝓝 (0 : X), ∀ y ∈ tsupport G, G (y + -x) = G y := hneg.eventually h
  filter_upwards [h, hi] with x hx hxi
  intro y
  by_cases hy : y ∈ tsupport G
  · exact hx y hy
  · by_cases hy' : y + x ∈ tsupport G
    · have h' := hxi (y + x) hy'
      rw [add_neg_cancel_right] at h'
      exact h'.symm
    · rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hy']

/-- Every neighbourhood of zero in `E` contains a compact open subgroup. -/
private theorem exists_compact_subgroup {N : Set E} (hN : N ∈ 𝓝 (0 : E)) :
    ∃ U : OpenAddSubgroup E, IsCompact (U : Set E) ∧ (U : Set E) ⊆ N := by
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero E).mem_iff.mp hN
  let H := (ValuativeRel.valuation E).ltAddSubgroup γ
  have hH : (H : Set E) ∈ 𝓝 (0 : E) :=
    (IsValuativeTopology.hasBasis_nhds_zero E).mem_of_mem (i := γ) trivial
  let U : OpenAddSubgroup E := ⟨H, H.isOpen_of_mem_nhds hH⟩
  refine ⟨U, (IsNonarchimedeanLocalField.isCompact_closedBall E (γ : ValuativeRel.ValueGroupWithZero E)
    ).of_isClosed_subset U.isClosed fun x (hx : ValuativeRel.valuation E x < γ) => hx.le, hγ⟩

/-- Every neighbourhood of zero in the trace-zero line contains a compact open subgroup. -/
private theorem exists_compact_subgroup_traceZero {N : Set (TraceZero F E)}
    (hN : N ∈ 𝓝 (0 : TraceZero F E)) :
    ∃ V : OpenAddSubgroup (TraceZero F E), IsCompact (V : Set (TraceZero F E)) ∧
      (V : Set (TraceZero F E)) ⊆ N := by
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hN
  obtain ⟨N', hN', hsub⟩ := hN
  obtain ⟨W, hWc, hWN⟩ := exists_compact_subgroup (N := N') (by simpa using hN')
  refine ⟨OpenAddSubgroup.comap (AddSubgroup.subtype _) continuous_subtype_val W, ?_, ?_⟩
  · exact (isClosed_traceZero (F := F)).isClosedEmbedding_subtypeVal.isCompact_preimage hWc
  · intro x hx
    exact hsub (hWN hx)

private theorem continuous_skew : Continuous (fun p : E × E => skew F p.1 p.2) := by
  have hσ := continuous_conj (F := F) (E := E)
  apply continuous_induced_rng.mpr
  show Continuous (fun p : E × E => (p.1 * σ p.2 - σ p.1 * p.2) / 2)
  fun_prop

private theorem skew_zero_right (b : E) : skew F b 0 = 0 := by
  apply Subtype.ext
  rw [skew_val]
  simp

private theorem skew_neg_right (b d : E) : skew F b (-d) = -skew F b d := by
  apply Subtype.ext
  rw [skew_val, AddSubgroup.coe_neg, skew_val, map_neg]
  ring

private theorem skew_sub_self (b d : E) : skew F b d = skew F (b - d) d := by
  have h := skew_add_left (F := F) (b - d) d d
  rwa [sub_add_cancel, skew_self, add_zero] at h

/-- Tube lemma: for small `u`, the commutator term `skew u β` is small uniformly on a
compact set of `β`. -/
private theorem eventually_skew_mem {K : Set E} (hK : IsCompact K) {V : Set (TraceZero F E)}
    (hV : V ∈ 𝓝 (0 : TraceZero F E)) : ∀ᶠ u in 𝓝 (0 : E), ∀ β ∈ K, skew F u β ∈ V := by
  apply hK.eventually_forall_of_forall_eventually
  intro β _
  have ht : Tendsto (fun p : E × E => skew F p.1 p.2) (𝓝 ((0 : E), β)) (𝓝 0) := by
    simpa only [skew_zero_left] using (continuous_skew (F := F) (E := E)).tendsto ((0 : E), β)
  exact ht hV

private theorem psi_nhds : ∀ᶠ u in 𝓝 (0 : E), ‖ψE.complex u - 1‖ < 1 / 2 := by
  have h : Continuous fun u : E => ‖ψE.complex u - 1‖ :=
    (ψE.continuous_complex.sub continuous_const).norm
  have h0 : ‖ψE.complex 0 - 1‖ < 1 / 2 := by
    rw [AddChar.map_zero_eq_one, sub_self, norm_zero]
    norm_num
  exact (isOpen_lt h continuous_const).mem_nhds h0

/-- The character is trivial on a subgroup on which it stays close to one. -/
private theorem psi_eq_one {U : OpenAddSubgroup E}
    (hU : (U : Set E) ⊆ {u | ‖ψE.complex u - 1‖ < 1 / 2}) : ∀ u ∈ U, ψE.complex u = 1 := by
  intro u hu
  apply Langlands.complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro m
  have h : ‖ψE.complex (m • u) - 1‖ < 1 / 2 := hU (nsmul_mem hu m)
  rwa [AddChar.map_nsmul_eq_pow] at h

private theorem cell_locallyConstant {k : group F E → ℂ} (hk : IsLocallyConstant k) :
    IsLocallyConstant (Function.uncurry (cell k 1)) := by
  have hc : Continuous (fun p : E × TraceZero F E => (w F E)⁻¹ * n p.1 p.2 * (1 : group F E)) :=
    (continuous_const.mul continuous_n2).mul continuous_const
  exact hk.comp_continuous hc

private theorem sec_one (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) :
    sec s χ μ φ h 1 = 0 := by
  simp [sec, lw_zero]

open Classical in
/-- The open-cell restriction of a translate of the box section. -/
private theorem cell_box (U : OpenAddSubgroup E) (hU : IsCompact (U : Set E))
    (V : OpenAddSubgroup (TraceZero F E)) (hV : IsCompact (V : Set (TraceZero F E)))
    (x : E × TraceZero F E) (hx : ∀ u ∈ U, skew F u x.1 ∈ V) (b : E) (c : TraceZero F E) :
    cell (rightN (-x.1) (-x.2) (sec s χ μ (Hecke.TestFunction.characteristic U.isClopen hU)
        (Hecke.TestFunction.characteristic V.isClopen hV))) 1 b c =
      if b + -x.1 ∈ U ∧ c + -x.2 ∈ V then 1 else 0 := by
  rw [cell_rightN, sec_cell, Hecke.TestFunction.characteristic_apply,
    Hecke.TestFunction.characteristic_apply, skew_neg_right, skew_sub_self b x.1]
  simp only [Set.indicator_apply, SetLike.mem_coe]
  by_cases h1 : b + -x.1 ∈ U
  · have hs : -skew F (b - x.1) x.1 ∈ V := neg_mem (hx _ (by rwa [sub_eq_add_neg]))
    have h2 : c + -x.2 + -skew F (b - x.1) x.1 ∈ V ↔ c + -x.2 ∈ V := add_mem_cancel_right hs
    by_cases h3 : c + -x.2 ∈ V
    · simp [h1, h3, h2.mpr h3]
    · simp [h1, h3, mt h2.mp h3]
  · simp [h1]

/-- The box section of a pair of compact open subgroups on which `ψE` is trivial has
nonzero Whittaker integral. -/
private theorem box_whittaker (U : OpenAddSubgroup E) (hU : IsCompact (U : Set E))
    (V : OpenAddSubgroup (TraceZero F E)) (hV : IsCompact (V : Set (TraceZero F E)))
    (hψ : ∀ u ∈ U, ψE.complex u = 1) :
    WhittakerIntegrable ψE dx dy (sec s χ μ (Hecke.TestFunction.characteristic U.isClopen hU)
        (Hecke.TestFunction.characteristic V.isClopen hV)) ∧
      whittaker ψE dx dy (sec s χ μ (Hecke.TestFunction.characteristic U.isClopen hU)
        (Hecke.TestFunction.characteristic V.isClopen hV)) ≠ 0 := by
  obtain ⟨hI, hW⟩ := sec_whittaker ψE dx dy s χ μ
    (Hecke.TestFunction.characteristic U.isClopen hU)
    (Hecke.TestFunction.characteristic V.isClopen hV)
  refine ⟨hI, ?_⟩
  have h1 : ∀ b, (Hecke.TestFunction.characteristic U.isClopen hU) b * ψE.complex (-b) =
      (U : Set E).indicator (fun _ => (1 : ℂ)) b := by
    intro b
    rw [Hecke.TestFunction.characteristic_apply]
    by_cases hb : b ∈ U
    · rw [Set.indicator_of_mem (show b ∈ (U : Set E) from hb), hψ (-b) (neg_mem hb), mul_one]
    · rw [Set.indicator_of_notMem (show b ∉ (U : Set E) from hb), zero_mul]
  rw [hW, integral_congr_ae (Filter.Eventually.of_forall h1)]
  simp only [Hecke.TestFunction.characteristic_apply]
  rw [integral_indicator_const _ U.isOpen.measurableSet,
    integral_indicator_const _ V.isOpen.measurableSet, Complex.real_smul, Complex.real_smul,
    mul_one, mul_one]
  have hUm : dx.measure.real (U : Set E) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨U.isOpen.measure_ne_zero dx.measure ⟨0, U.zero_mem⟩,
      hU.measure_lt_top.ne⟩
  have hVm : dy.measure.real (V : Set (TraceZero F E)) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨V.isOpen.measure_ne_zero dy.measure ⟨0, V.zero_mem⟩,
      hV.measure_lt_top.ne⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hUm) (Complex.ofReal_ne_zero.mpr hVm)

open Classical in
/-- A section whose open-cell restriction is invariant under `U × V` and whose commutator
terms stay in `V` is a finite combination of translates of the box section. -/
private theorem mem_span {k : group F E → ℂ} (hk : k ∈ induced s χ μ)
    (U : OpenAddSubgroup E) (hU : IsCompact (U : Set E))
    (V : OpenAddSubgroup (TraceZero F E)) (hV : IsCompact (V : Set (TraceZero F E)))
    (hc : HasCompactSupport (Function.uncurry (cell k 1)))
    (hinv : ∀ p q : E × TraceZero F E, q.1 ∈ U → q.2 ∈ V →
      Function.uncurry (cell k 1) (p + q) = Function.uncurry (cell k 1) p)
    (hskew : ∀ u ∈ U, ∀ p ∈ tsupport (Function.uncurry (cell k 1)), skew F u p.1 ∈ V) :
    k ∈ Submodule.span ℂ (Set.range fun p : E × TraceZero F E =>
      rightN p.1 p.2 (sec s χ μ (Hecke.TestFunction.characteristic U.isClopen hU)
        (Hecke.TestFunction.characteristic V.isClopen hV))) := by
  set B := sec s χ μ (Hecke.TestFunction.characteristic U.isClopen hU)
    (Hecke.TestFunction.characteristic V.isClopen hV) with hB
  set G := Function.uncurry (cell k 1) with hG
  obtain ⟨H, hH⟩ : ∃ H : AddSubgroup (E × TraceZero F E), ∀ p, p ∈ H ↔ p.1 ∈ U ∧ p.2 ∈ V :=
    ⟨U.toAddSubgroup.prod V.toAddSubgroup, fun p => AddSubgroup.mem_prod⟩
  have hHo : IsOpen (H : Set (E × TraceZero F E)) := by
    have he : (H : Set (E × TraceZero F E)) = (U : Set E) ×ˢ (V : Set (TraceZero F E)) :=
      Set.ext fun p => hH p
    rw [he]
    exact U.isOpen.prod V.isOpen
  let mk : E × TraceZero F E → (E × TraceZero F E) ⧸ H := QuotientAddGroup.mk
  have hmk : ∀ x y, mk x = mk y ↔ -x + y ∈ H := fun x y => QuotientAddGroup.eq
  obtain ⟨t, htK, hcover⟩ := hc.isCompact.elim_nhds_subcover (fun x => {y | -x + y ∈ H})
    (fun x _ => (hHo.preimage (continuous_const.add continuous_id :
      Continuous fun y : E × TraceZero F E => -x + y)).mem_nhds (by simp [H.zero_mem]))
  let S := t.image mk
  let rep := Function.invFunOn mk (t : Set (E × TraceZero F E))
  have hrep : ∀ q ∈ S, rep q ∈ t ∧ mk (rep q) = q := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
    have h : ∃ x ∈ (t : Set (E × TraceZero F E)), mk x = q := ⟨x, Finset.mem_coe.mpr hx, hxq⟩
    exact ⟨Finset.mem_coe.mp (Function.invFunOn_mem h), Function.invFunOn_eq h⟩
  have hBmem : B ∈ induced s χ μ := sec_mem s χ μ _ _
  have heq : k = ∑ q ∈ S, G (rep q) • rightN (-(rep q).1) (-(rep q).2) B := by
    have hmem : k - ∑ q ∈ S, G (rep q) • rightN (-(rep q).1) (-(rep q).2) B ∈
        induced s χ μ :=
      Submodule.sub_mem _ hk (Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ _ (rightN_mem hBmem _ _))
    refine sub_eq_zero.mp (eq_zero_of_cell s χ μ _ hmem fun b c => ?_)
    have hcs : cell (k - ∑ q ∈ S, G (rep q) • rightN (-(rep q).1) (-(rep q).2) B) 1 b c =
        G (b, c) - ∑ q ∈ S, G (rep q) * cell (rightN (-(rep q).1) (-(rep q).2) B) 1 b c := by
      simp only [hG, cell, Function.uncurry_apply_pair, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ q ∈ S, G (rep q) * cell (rightN (-(rep q).1) (-(rep q).2) B) 1 b c =
        if mk (b, c) = q then G (rep q) else 0 := by
      intro q hq
      obtain ⟨hrt, hrq⟩ := hrep q hq
      have hx : ∀ u ∈ U, skew F u (rep q).1 ∈ V := fun u hu => hskew u hu _ (htK _ hrt)
      rw [hB, cell_box (s := s) (χ := χ) (μ := μ) U hU V hV (rep q) hx b c]
      have hiff : (b + -(rep q).1 ∈ U ∧ c + -(rep q).2 ∈ V) ↔ mk (rep q) = mk (b, c) := by
        rw [hmk, hH, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
          add_comm (-(rep q).1), add_comm (-(rep q).2)]
      by_cases hbc : mk (b, c) = q
      · rw [ite_eq_left (hiff.mpr (hrq.trans hbc.symm)), ite_eq_left hbc, mul_one]
      · rw [ite_eq_right (show ¬(b + -(rep q).1 ∈ U ∧ c + -(rep q).2 ∈ V) from
          fun h => hbc ((hiff.mp h).symm.trans hrq)), ite_eq_right hbc, mul_zero]
    rw [hcs, Finset.sum_congr rfl hterm, Finset.sum_ite_eq, sub_eq_zero]
    split_ifs with hin
    · obtain ⟨_, hr⟩ := hrep _ hin
      obtain ⟨h11, h12⟩ := (hH _).mp ((hmk _ _).mp hr)
      have h' := hinv (rep (mk (b, c))) _ h11 h12
      rw [add_neg_cancel_left] at h'
      exact h'
    · by_contra hne
      apply hin
      obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.mp (hcover (subset_tsupport _ hne))
      exact Finset.mem_image.mpr ⟨x, hxt, (hmk _ _).mpr hx⟩
  rw [heq]
  exact Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(-(rep q).1, -(rep q).2), rfl⟩)

/-- On the span of the translates of a box, membership, integrability and the comparison
of an arbitrary Whittaker form with the Whittaker integral propagate from the box. -/
private theorem span_property (B : group F E → ℂ) (hB : B ∈ induced s χ μ)
    (hBI : WhittakerIntegrable ψE dx dy B) {g : group F E → ℂ}
    (hg : g ∈ Submodule.span ℂ (Set.range fun p : E × TraceZero F E => rightN p.1 p.2 B)) :
    g ∈ induced s χ μ ∧ WhittakerIntegrable ψE dx dy g ∧
      ∀ L, IsWhittakerForm ψE (induced s χ μ) L →
        L g * whittaker ψE dx dy B = whittaker ψE dx dy g * L B := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, c⟩, rfl⟩ := hx
    refine ⟨rightN_mem hB b c, integrable_rightN ψE dx dy hBI b c, fun L hL => ?_⟩
    show L (rightN b c B) * _ = whittaker ψE dx dy (rightN b c B) * L B
    rw [((hL B hB).2.2 b c).2, whittaker_rightN]
    ring
  | zero =>
    refine ⟨Submodule.zero_mem _, integrable_zero' ψE dx dy, fun L hL => ?_⟩
    have h0 : L 0 = 0 := by
      have h := (hL B hB).2.1 0
      rwa [zero_smul, zero_mul] at h
    rw [h0, whittaker_zero, zero_mul, zero_mul]
  | add x y _ _ hx hy =>
    obtain ⟨hxI, hxW, hxL⟩ := hx
    obtain ⟨hyI, hyW, hyL⟩ := hy
    obtain ⟨hI, hW⟩ := integrable_add ψE dx dy hxW hyW
    refine ⟨Submodule.add_mem _ hxI hyI, hI, fun L hL => ?_⟩
    rw [(hL x hxI).1 y hyI, hW, add_mul, add_mul, hxL L hL, hyL L hL]
  | smul a x _ hx =>
    obtain ⟨hxI, hxW, hxL⟩ := hx
    refine ⟨Submodule.smul_mem _ a hxI, integrable_smul ψE dx dy hxW a, fun L hL => ?_⟩
    rw [(hL x hxI).2.1 a, whittaker_smul, mul_assoc, hxL L hL, mul_assoc]

/-- Two sections vanishing at the identity lie in the span of the translates of a common
box section with nonzero Whittaker integral. -/
private theorem exists_box {k₁ k₂ : group F E → ℂ} (hk₁ : k₁ ∈ induced s χ μ) (h₁ : k₁ 1 = 0)
    (hk₂ : k₂ ∈ induced s χ μ) (h₂ : k₂ 1 = 0) :
    ∃ B ∈ induced s χ μ, B 1 = 0 ∧ WhittakerIntegrable ψE dx dy B ∧
      whittaker ψE dx dy B ≠ 0 ∧
      k₁ ∈ Submodule.span ℂ (Set.range fun p : E × TraceZero F E => rightN p.1 p.2 B) ∧
      k₂ ∈ Submodule.span ℂ (Set.range fun p : E × TraceZero F E => rightN p.1 p.2 B) := by
  have hc₁ := cell_hasCompactSupport hk₁ h₁
  have hc₂ := cell_hasCompactSupport hk₂ h₂
  have hN := (invariant_near_zero (cell_locallyConstant hk₁.1) hc₁).and
    (invariant_near_zero (cell_locallyConstant hk₂.1) hc₂)
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ :=
    mem_nhds_prod_iff.mp (show _ ∈ 𝓝 ((0 : E), (0 : TraceZero F E)) from hN)
  obtain ⟨V, hVc, hVN⟩ := exists_compact_subgroup_traceZero hN₂
  have hV0 : (V : Set (TraceZero F E)) ∈ 𝓝 0 := V.isOpen.mem_nhds V.zero_mem
  have hU' := (show ∀ᶠ u in 𝓝 (0 : E), u ∈ N₁ from hN₁).and ((psi_nhds ψE).and
    ((eventually_skew_mem (hc₁.isCompact.image continuous_fst) hV0).and
      (eventually_skew_mem (hc₂.isCompact.image continuous_fst) hV0)))
  obtain ⟨U, hUc, hUN⟩ := exists_compact_subgroup hU'
  have hψ : ∀ u ∈ U, ψE.complex u = 1 := psi_eq_one ψE fun u hu => (hUN hu).2.1
  obtain ⟨hBI, hBW⟩ := box_whittaker ψE dx dy (s := s) (χ := χ) (μ := μ) U hUc V hVc hψ
  refine ⟨sec s χ μ (Hecke.TestFunction.characteristic U.isClopen hUc)
    (Hecke.TestFunction.characteristic V.isClopen hVc), sec_mem s χ μ _ _, sec_one _ _, hBI,
    hBW, ?_, ?_⟩
  · refine mem_span hk₁ U hUc V hVc hc₁
      (fun p q hq1 hq2 => (hsub ⟨(hUN hq1).1, hVN hq2⟩).1 p) ?_
    exact fun u hu p hp => (hUN hu).2.2.1 p.1 ⟨p, hp, rfl⟩
  · refine mem_span hk₂ U hUc V hVc hc₂
      (fun p q hq1 hq2 => (hsub ⟨(hUN hq1).1, hVN hq2⟩).2 p) ?_
    exact fun u hu p hp => (hUN hu).2.2.2 p.1 ⟨p, hp, rfl⟩

/-- Sections vanishing at the identity are Whittaker integrable. -/
private theorem integrable_of_one {k : group F E → ℂ} (hk : k ∈ induced s χ μ) (hk1 : k 1 = 0) :
    WhittakerIntegrable ψE dx dy k := by
  obtain ⟨B, hB, -, hBI, -, hkB, -⟩ := exists_box ψE dx dy hk hk1 hk hk1
  exact (span_property ψE dx dy B hB hBI hkB).2.1

/-- On sections vanishing at the identity, every Whittaker form is proportional to the
Whittaker integral. -/
private theorem form_compare {k h0 : group F E → ℂ} (hk : k ∈ induced s χ μ) (hk1 : k 1 = 0)
    (hh0 : h0 ∈ induced s χ μ) (hh01 : h0 1 = 0) {L : (group F E → ℂ) → ℂ}
    (hL : IsWhittakerForm ψE (induced s χ μ) L) :
    L k * whittaker ψE dx dy h0 = whittaker ψE dx dy k * L h0 := by
  obtain ⟨B, hB, -, hBI, hBW, hkB, hhB⟩ := exists_box ψE dx dy hk hk1 hh0 hh01
  have e1 := (span_property ψE dx dy B hB hBI hkB).2.2 L hL
  have e2 := (span_property ψE dx dy B hB hBI hhB).2.2 L hL
  apply mul_right_cancel₀ hBW
  linear_combination whittaker ψE dx dy h0 * e1 - whittaker ψE dx dy k * e2

end Decomposition

section Main

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E] [MeasurableSpace E] [BorelSpace E]
  (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
  (dy : AdditiveHaarMeasure (TraceZero F E))
  {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

private theorem rightN_sub (b : E) (c : TraceZero F E) (f g : group F E → ℂ) :
    rightN b c (f - g) = rightN b c f - rightN b c g := rfl

private theorem rightN_add (b : E) (c : TraceZero F E) (f g : group F E → ℂ) :
    rightN b c (f + g) = rightN b c f + rightN b c g := rfl

private theorem rightN_smul (b : E) (c : TraceZero F E) (z : ℂ) (f : group F E → ℂ) :
    rightN b c (z • f) = z • rightN b c f := rfl

private theorem diff_mem {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E)
    (c : TraceZero F E) : rightN b c f - f ∈ induced s χ μ :=
  Submodule.sub_mem _ (rightN_mem hf b c) hf

private theorem diff_one {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E)
    (c : TraceZero F E) : (rightN b c f - f) 1 = 0 := by
  rw [Pi.sub_apply, rightN_one hf, sub_self]

private theorem whittaker_sub {f g : group F E → ℂ} (hf : WhittakerIntegrable ψE dx dy f)
    (hg : WhittakerIntegrable ψE dx dy g) :
    whittaker ψE dx dy (f - g) = whittaker ψE dx dy f - whittaker ψE dx dy g := by
  have he : f - g = f + (-1 : ℂ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [he, (integrable_add ψE dx dy hf (integrable_smul ψE dx dy hg (-1))).2, whittaker_smul]
  ring

private theorem whittaker_diff {f : group F E → ℂ} (hf : WhittakerIntegrable ψE dx dy f)
    (b : E) (c : TraceZero F E) :
    whittaker ψE dx dy (rightN b c f - f) = (ψE.complex b - 1) * whittaker ψE dx dy f := by
  rw [whittaker_sub ψE dx dy (integrable_rightN ψE dx dy hf b c) hf, whittaker_rightN]
  ring

/-- The Whittaker integral kills differences of central translates. -/
private theorem whittaker_central {u0 : E} (hu0 : ψE.complex u0 ≠ 1) {h : group F E → ℂ}
    (hh : h ∈ induced s χ μ) (z : TraceZero F E) :
    whittaker ψE dx dy (rightN 0 z h - h) = 0 := by
  have hkI := integrable_of_one ψE dx dy (diff_mem hh 0 z) (diff_one hh 0 z)
  have hDI := integrable_of_one ψE dx dy (diff_mem hh u0 0) (diff_one hh u0 0)
  have hcomm : rightN u0 0 (rightN 0 z h - h) - (rightN 0 z h - h) =
      rightN 0 z (rightN u0 0 h - h) - (rightN u0 0 h - h) := by
    have hc : rightN u0 0 (rightN 0 z h) = rightN 0 z (rightN u0 0 h) := by
      rw [rightN_rightN, rightN_rightN, skew_zero_left, skew_zero_right]
      simp only [add_zero, zero_add]
    rw [rightN_sub, rightN_sub, hc]
    abel
  have h1 := whittaker_diff ψE dx dy hkI u0 0
  rw [hcomm, whittaker_diff ψE dx dy hDI 0 z, AddChar.map_zero_eq_one, sub_self,
    zero_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (sub_ne_zero.mpr hu0)

/-- The regularized integral does not depend on the shift. -/
private theorem regular_eq {u0 u : E} (hu0 : ψE.complex u0 ≠ 1) (hu : ψE.complex u ≠ 1)
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) :
    regularWhittaker ψE dx dy u0 f = regularWhittaker ψE dx dy u f := by
  unfold regularWhittaker
  have hA := diff_mem hf u 0
  have hAI := integrable_of_one ψE dx dy hA (diff_one hf u 0)
  have hB := diff_mem hf u0 0
  have hBI := integrable_of_one ψE dx dy hB (diff_one hf u0 0)
  have hAAI := integrable_of_one ψE dx dy (diff_mem hA u0 0) (diff_one hA u0 0)
  have hBBI := integrable_of_one ψE dx dy (diff_mem hB u 0) (diff_one hB u 0)
  have hh : rightN u 0 (rightN u0 0 f) ∈ induced s χ μ := rightN_mem (rightN_mem hf u0 0) u 0
  have hcomm : (rightN u0 0 (rightN u 0 f - f) - (rightN u 0 f - f)) -
      (rightN u 0 (rightN u0 0 f - f) - (rightN u0 0 f - f)) =
      rightN 0 (skew F u0 u - skew F u u0) (rightN u 0 (rightN u0 0 f)) -
        rightN u 0 (rightN u0 0 f) := by
    rw [rightN_sub, rightN_sub, ← rightN_swap]
    abel
  have h1 := whittaker_sub ψE dx dy hAAI hBBI
  rw [hcomm, whittaker_central ψE dx dy hu0 hh, whittaker_diff ψE dx dy hAI,
    whittaker_diff ψE dx dy hBI] at h1
  rw [div_eq_div_iff (sub_ne_zero.mpr hu0) (sub_ne_zero.mpr hu)]
  linear_combination h1

/-- The regularized integral is a Whittaker form. -/
private theorem regular_form {u0 : E} (hu0 : ψE.complex u0 ≠ 1) :
    IsWhittakerForm ψE (induced s χ μ) (regularWhittaker ψE dx dy u0) := by
  intro f hf
  have hD := diff_mem hf u0 0
  have hDI := integrable_of_one ψE dx dy hD (diff_one hf u0 0)
  refine ⟨fun g hg => ?_, fun z => ?_, fun b c => ⟨rightN_mem hf b c, ?_⟩⟩
  · have hEI := integrable_of_one ψE dx dy (diff_mem hg u0 0) (diff_one hg u0 0)
    unfold regularWhittaker
    have he : rightN u0 0 (f + g) - (f + g) = (rightN u0 0 f - f) + (rightN u0 0 g - g) := by
      rw [rightN_add]
      abel
    rw [he, (integrable_add ψE dx dy hDI hEI).2, add_div]
  · unfold regularWhittaker
    have he : rightN u0 0 (z • f) - z • f = z • (rightN u0 0 f - f) := by
      rw [rightN_smul, smul_sub]
    rw [he, whittaker_smul, mul_div_assoc]
  · unfold regularWhittaker
    have hh : rightN b c (rightN u0 0 f) ∈ induced s χ μ := rightN_mem (rightN_mem hf u0 0) b c
    have hTI := integrable_of_one ψE dx dy (diff_mem hh 0 (skew F u0 b - skew F b u0))
      (diff_one hh 0 _)
    have hRI := integrable_rightN ψE dx dy hDI b c
    have he : rightN u0 0 (rightN b c f) - rightN b c f =
        (rightN 0 (skew F u0 b - skew F b u0) (rightN b c (rightN u0 0 f)) -
          rightN b c (rightN u0 0 f)) + rightN b c (rightN u0 0 f - f) := by
      rw [rightN_swap f u0 b 0 c, rightN_sub]
      abel
    rw [he, (integrable_add ψE dx dy hTI hRI).2, whittaker_central ψE dx dy hu0 hh, zero_add,
      whittaker_rightN, mul_div_assoc]

/-- On integrable sections the regularized integral is the iterated integral. -/
private theorem regular_eq_whittaker {u0 : E} (hu0 : ψE.complex u0 ≠ 1)
    {f : group F E → ℂ} (hfI : WhittakerIntegrable ψE dx dy f) :
    regularWhittaker ψE dx dy u0 f = whittaker ψE dx dy f := by
  unfold regularWhittaker
  rw [whittaker_diff ψE dx dy hfI, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu0)]

/-- Every Whittaker form is a multiple of the regularized integral. -/
private theorem regular_unique {u0 : E} (hu0 : ψE.complex u0 ≠ 1) {B : group F E → ℂ}
    (hB : B ∈ induced s χ μ) (hB1 : B 1 = 0) (hBW : whittaker ψE dx dy B ≠ 0)
    {L : (group F E → ℂ) → ℂ} (hL : IsWhittakerForm ψE (induced s χ μ) L)
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) :
    L f = L B / whittaker ψE dx dy B * regularWhittaker ψE dx dy u0 f := by
  have hc := form_compare ψE dx dy (diff_mem hf u0 0) (diff_one hf u0 0) hB hB1 hL
  have hLD : L (rightN u0 0 f - f) = (ψE.complex u0 - 1) * L f := by
    have hneg : (-1 : ℂ) • f ∈ induced s χ μ := Submodule.smul_mem _ _ hf
    have e : rightN u0 0 f - f = rightN u0 0 f + (-1 : ℂ) • f := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [e, (hL _ (rightN_mem hf u0 0)).1 _ hneg, (hL f hf).2.1, ((hL f hf).2.2 u0 0).2]
    ring
  rw [hLD] at hc
  unfold regularWhittaker
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hBW (sub_ne_zero.mpr hu0))]
  linear_combination hc

end Main

/-- Existence and uniqueness of the Whittaker functional on the induced representation of
`SU(2,1)`, with its comparison to the iterated and regularized Whittaker integrals. -/
theorem whittakerStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    WhittakerStatement F E := by
  intro ψE dx dy χ μ _ _ s I
  obtain ⟨u0, hu0⟩ : ∃ u, ψE.complex u ≠ 1 := by
    by_contra h
    refine ψE.nontrivial (DFunLike.ext _ _ fun x => Circle.ext ?_)
    have hx : ψE.complex x = 1 := by
      by_contra hx
      exact h ⟨x, hx⟩
    rw [AddChar.one_apply, Circle.coe_one]
    exact hx
  obtain ⟨B, hB, hB1, hBI, hBW, -, -⟩ := exists_box ψE dx dy
    (Submodule.zero_mem (induced s χ μ)) rfl (Submodule.zero_mem (induced s χ μ)) rfl
  refine ⟨regularWhittaker ψE dx dy u0, ⟨B, hB, ?_⟩, regular_form ψE dx dy hu0,
    fun L hL => ⟨L B / whittaker ψE dx dy B, fun f hf => regular_unique ψE dx dy hu0 hB hB1 hBW
      hL hf⟩,
    fun f hf => ⟨fun hfI => regular_eq_whittaker ψE dx dy hu0 hfI, fun u hu =>
      ⟨cell_hasCompactSupport (diff_mem hf u 0) (diff_one hf u 0),
        regular_eq ψE dx dy hu0 hu hf⟩⟩⟩
  rw [regular_eq_whittaker ψE dx dy hu0 hBI]
  exact hBW

end Langlands.Endoscopy.SU21
