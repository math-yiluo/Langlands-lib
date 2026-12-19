import Langlands.Endoscopy.SU21.TestSection
import Langlands.Endoscopy.TateRecoveryExample
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Representation.Shahidi.Induction
import Langlands.Topology.LocallyProfiniteProof
import Langlands.LocalField.NonzeroParameter
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Unique test sections and the Whittaker value for the unitary group in three variables

AGIKMS §2.7, proof of Proposition 2.7.4, printed pp. 60–62. The section with
tensor restriction `φ ⊗ h` on the open cell is defined from the last row
`(r₁, r₂, r₃)` and is zero when `r₁ = 0`. Uniqueness uses the Bruhat
decomposition read off from the last row and local constancy at the identity.
-/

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

/-- The candidate section: zero off the open cell, and on it the weight of the lower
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

private theorem section_unique (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E))
    (f f' : group F E → ℂ) (hf : IsTestSection s χ μ φ h f)
    (hf' : IsTestSection s χ μ φ h f') : f = f' := by
  have hd := eq_zero_of_cell s χ μ (f - f') (sub_mem hf.1 hf'.1) (fun b c => by
    have e := hf.2 b c
    have e' := hf'.2 b c
    unfold cell at e e' ⊢
    rw [Pi.sub_apply, e, e', sub_self])
  exact sub_eq_zero.mp hd

end Uniqueness

section Main

variable {F : Type u} {E : Type v}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [IsModuleTopology F E]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E

/-- The Whittaker integral of a section with tensor restriction `φ ⊗ h`. -/
private theorem whittaker_eq (ψ : UnitaryAdditiveCharacter F) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (φ : SchwartzBruhat E)
    (h : SchwartzBruhat (TraceZero F E)) (f : group F E → ℂ)
    (hf : ∀ b c, cell f 1 b c = φ b * h c) :
    whittaker (ψ.tracePullback (E := E)) dx dy f =
      fourierTransform (ψ.tracePullback (E := E)) dx φ (-1) * lineFourier ψ dy h 0 := by
  unfold whittaker
  simp_rw [hf]
  have hb : ∀ b, ∫ c, φ b * h c * (ψ.tracePullback (E := E)).complex (-b) ∂dy.measure =
      ((ψ.tracePullback (E := E)).complex (b * -1) * φ b) * ∫ c, h c ∂dy.measure := by
    intro b
    rw [← integral_const_mul]
    congr 1
    funext c
    rw [mul_neg_one]
    ring
  simp_rw [hb]
  rw [integral_mul_const]
  refine congrArg₂ (· * ·) rfl ?_
  unfold lineFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [beta]

/-- A field test with transform supported on the units and a central test given by the
characteristic function of the integral points of the skew line. -/
private theorem tests_exist [TotallyDisconnectedSpace E] (ψ : UnitaryAdditiveCharacter F)
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (hdx : IsSelfDual (ψ.tracePullback (E := E)) dx) :
    ∃ (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)),
      TateRecovery.SupportedAway (fourierTransform (ψ.tracePullback (E := E)) dx φ) ∧
      fourierTransform (ψ.tracePullback (E := E)) dx φ (-1) * lineFourier ψ dy h 0 ≠ 0 := by
  have hφ := (TateRecovery.unitTest (ψ.tracePullback (E := E)) dx hdx).property
  let V : Set (TraceZero F E) := {x | ValuativeRel.valuation E x.val ≤ 1}
  have hK : IsClopen {x : E | ValuativeRel.valuation E x ≤ 1} := by
    simpa only [Valuation.restrict_le_one_iff] using
      (ValuativeRel.valuation E).isClopen_closedBall (r := 1) one_ne_zero
  have hclosed : IsClosed (Parameters.traceZero ι : Set E) := by
    have he : (Parameters.traceZero ι : Set E) = {x | x + σ x = 0} :=
      Set.ext fun x => Iff.rfl
    rw [he]
    exact isClosed_eq (continuous_id.add continuous_conj) continuous_const
  have hVo : IsClopen V := hK.preimage continuous_subtype_val
  have hVc : IsCompact V := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (IsNonarchimedeanLocalField.isCompact_closedBall E 1)
  refine ⟨(TateRecovery.unitTest (ψ.tracePullback (E := E)) dx hdx).val,
    Hecke.TestFunction.characteristic hVo hVc, hφ.2.1, ?_⟩
  have h1 : fourierTransform (ψ.tracePullback (E := E)) dx
      (TateRecovery.unitTest (ψ.tracePullback (E := E)) dx hdx).val (-1) = 1 := by
    rw [hφ.2.2]
    simp
  have h2 : lineFourier ψ dy (Hecke.TestFunction.characteristic hVo hVc) 0 =
      ((dy.measure.real V : ℝ) : ℂ) := by
    unfold lineFourier
    have hi : ∀ t : TraceZero F E, ψ.complex (beta t 0) *
        Hecke.TestFunction.characteristic hVo hVc t = V.indicator (fun _ => (1 : ℂ)) t := by
      intro t
      simp [beta]
    simp_rw [hi]
    rw [integral_indicator_const _ hVo.isOpen.measurableSet]
    simp
  rw [h1, h2, one_mul]
  have hpos : 0 < dy.measure V := hVo.isOpen.measure_pos dy.measure ⟨0, by simp [V]⟩
  have hfin : dy.measure V < ⊤ := hVc.measure_lt_top
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

end Main

/-- Proposition 2.7.4 of AGIKMS for the special unitary group in three variables: every
tensor `φ ⊗ h` on the open cell extends uniquely to a section of the normalized induction,
its Whittaker integral is `φ̂(-1) ĥ(0)`, and there are tensors with `φ̂` supported away from
zero and nonzero pairing. -/
theorem testSection (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    TestSectionStatement F E := by
  unfold TestSectionStatement
  intro ψ dx dy ψE hdx _
  have := LocalFieldTopology.totallyDisconnectedSpace E
  refine ⟨tests_exist ψ dx dy hdx, ?_⟩
  intro χ μ _ _ s φ h
  have hsec : IsTestSection s χ μ φ h (sec s χ μ φ h) :=
    ⟨sec_mem s χ μ φ h, sec_cell s χ μ φ h⟩
  exact ⟨⟨sec s χ μ φ h, hsec, fun f hf => section_unique s χ μ φ h f _ hf hsec⟩,
    fun f hf => whittaker_eq ψ dx dy φ h f hf.2⟩

end Langlands.Endoscopy.SU21
