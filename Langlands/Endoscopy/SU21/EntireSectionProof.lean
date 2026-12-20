import Langlands.Endoscopy.SU21.EntireSection
import Langlands.Endoscopy.SU21.WhittakerProof
import Langlands.Endoscopy.SU21.JacquetProof

/-! # Entire sections and the holomorphic continuation of the Whittaker integral

This file proves `Langlands.Endoscopy.SU21.EntireSectionStatement` (AGIKMS §2.7, p. 60).
A vector `v` of `I(z, χ, μ)` lifts to the family `exp((z - s) log ρ(g)) v(g)`, where `ρ` is
the largest normalized absolute value of an entry of the last row; with `ρ` the absolute
value of the lower left entry, the same construction applied to the test section at `s = 0`
gives an entire family with prescribed tensor restriction on the open cell. For an entire
family the differences `R_{n(u,0)} f_s - f_s` vanish near the identity uniformly in `s`, so
their open-cell restrictions are supported in one compact set; a locally constant function
with compact support has finite range, which writes the regularized Whittaker integral as a
finite sum of entire functions. On `Re s > 0` the comparison with the iterated integral comes
from `jacquet` and `whittakerStatement`.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root Filter
open scoped Topology NNReal

namespace Langlands.Endoscopy.SU21

universe u v

set_option linter.unusedSectionVars false

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology

local notation "𝐍" => LocalField.residueNormalizedAbsoluteValue

namespace EntireSectionProof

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

private theorem m_one : m F E 1 = 1 := by
  have h := m_mul (F := F) (E := E) 1 1
  rw [mul_one] at h
  exact mul_eq_left.mp h.symm

private theorem w_mul_w : w F E * w F E = 1 :=
  mul_eq_one_iff_eq_inv.mpr (w_inv F E).symm

/-- The last row of a group element is not zero. -/
private theorem last_row_ne_zero (g : group F E) :
    ¬ ((g.val : Mat) 2 0 = 0 ∧ (g.val : Mat) 2 1 = 0 ∧ (g.val : Mat) 2 2 = 0) := by
  rintro ⟨h0, h1, h2⟩
  have hd := congrArg Units.val g.property.1
  change (g.val : Mat).det = 1 at hd
  rw [Matrix.det_fin_three, h0, h1, h2] at hd
  simp at hd

variable [CharZero E]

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

private theorem central_coordinate (y : TraceZero F E) (a : Eˣ) :
    (skewPart F (-y.val / ((a : E) * σ (a : E)))).val =
      -y.val / ((a : E) * σ (a : E)) := by
  simp only [skewPart, map_div₀, map_neg, bar_traceZero, neg_neg, map_mul,
    conjugation_involutive F E (a : E)]
  rw [mul_comm (σ (a : E))]
  ring

end Algebra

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

/-- The section with tensor restriction `φ ⊗ h` on the open cell, zero on the Borel subgroup. -/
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
      exact last_row_ne_zero g ⟨h0, h1, h2⟩
    have hz : sec s χ μ φ h g0 = 0 := by simp only [sec, h0, lw_zero, zero_mul]
    filter_upwards [hT.isOpen_compl.mem_nhds hg0] with g hg
    rw [hz]
    by_contra hne
    obtain ⟨b, hb, c, hc, h1, h2⟩ := sec_ne_zero s χ μ φ h g hne
    exact hg ⟨⟨g, ⟨(b, pivot b c), ⟨(b, c), ⟨hb, hc⟩, rfl⟩⟩⟩, ⟨h1, h2⟩, rfl⟩
  · exact sec_eventually_open s χ μ φ h g0 h0

private theorem sec_mem : sec s χ μ φ h ∈ induced s χ μ :=
  ⟨sec_locallyConstant s χ μ φ h, fun a b c g => by rw [sec_law, weight_apply]⟩

/-- The normalized absolute value is locally constant away from zero. -/
private theorem abs_eventually_eq {x0 : E} (hx0 : x0 ≠ 0) :
    ∀ᶠ x in 𝓝 x0, 𝐍 E x = 𝐍 E x0 := by
  have hu : x0 = ((Units.mk0 x0 hx0 : Eˣ) : E) := rfl
  rw [hu, ← IsOpenUnits.isOpenEmbedding_unitsVal.map_nhds_eq, eventually_map]
  filter_upwards [(Plancherel.fieldNormUnits_isLocallyConstant E).eventually_eq
    (Units.mk0 x0 hx0)] with v hv
  have h := congrArg (fun r : ℝ≥0ˣ => ((r : ℝ≥0) : ℝ)) hv
  simpa only [Plancherel.fieldNormUnits_val] using h

/-- Near a point, the normalized absolute value stays below a bound it does not exceed, and
keeps the value of the bound if it attains it. -/
private theorem abs_eventually_le {x0 : E} {M : ℝ} (hM : 0 < M) (hx0 : 𝐍 E x0 ≤ M) :
    ∀ᶠ x in 𝓝 x0, 𝐍 E x ≤ M ∧ (𝐍 E x0 = M → 𝐍 E x = M) := by
  rcases hx0.lt_or_eq with hlt | heq
  · filter_upwards [(Plancherel.continuous_residueNormalizedAbsoluteValue E).continuousAt.eventually
      (gt_mem_nhds hlt)] with x hx
    exact ⟨hx.le, fun h => absurd h hlt.ne⟩
  · have hne : x0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at heq
      exact hM.ne heq
    filter_upwards [abs_eventually_eq hne] with x hx
    exact ⟨(hx.trans heq).le, fun _ => hx.trans heq⟩

end Constancy

section Lift

variable {F : Type u} {E : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [IsModuleTopology F E]
  {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

local notation "σ" => conjugation F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

/-- The family `s ↦ exp((z - s) log ρ(g)) v(g)` attached to a vector at the parameter `z`. -/
private def lift (z : ℂ) (ρ : group F E → ℝ) (v : group F E → ℂ) (s : ℂ) (g : group F E) : ℂ :=
  Complex.exp ((z - s) * (Real.log (ρ g) : ℂ)) * v g

/-- If `ρ` transforms by `|a|⁻¹` on the left and is positive and locally constant where `v`
does not vanish, then the lift of `v ∈ I(z)` is an entire family through `v`. -/
private theorem lift_isEntireSection {z : ℂ} {v : group F E → ℂ} (hv : v ∈ induced z χ μ)
    {ρ : group F E → ℝ}
    (hρ : ∀ (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E),
      ρ (m F E a * n b c * g) = (𝐍 E a)⁻¹ * ρ g)
    (hpos : ∀ g, v g ≠ 0 → 0 < ρ g)
    (hloc : ∀ g, v g ≠ 0 → ∀ᶠ g' in 𝓝 g, ρ g' = ρ g) :
    IsEntireSection χ μ (lift z ρ v) ∧ lift z ρ v z = v := by
  have hsw : IsLocallyConstant (Function.swap (lift z ρ v)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g0
    by_cases h0 : v g0 = 0
    · filter_upwards [hv.1.eventually_eq g0] with g hg
      funext s
      simp only [Function.swap, lift, hg, h0, mul_zero]
    · filter_upwards [hv.1.eventually_eq g0, hloc g0 h0] with g hg hg'
      funext s
      simp only [Function.swap, lift, hg, hg']
  refine ⟨⟨fun s => ⟨hsw.comp (fun F => F s), fun a b c g => ?_⟩, hsw, fun g => ?_⟩, ?_⟩
  · simp only [lift]
    rw [hv.2, hρ]
    by_cases h0 : v g = 0
    · simp [h0]
    have hρg := hpos g h0
    have ha : 0 < 𝐍 E (a : E) := (AbsoluteValue.pos_iff _).mpr a.ne_zero
    rw [Real.log_mul (inv_ne_zero ha.ne') hρg.ne', Real.log_inv, TateRecovery.absPower,
      TateRecovery.absPower]
    have key : Complex.exp ((z - s) * ((-Real.log (𝐍 E (a : E)) + Real.log (ρ g) : ℝ) : ℂ)) *
        Complex.exp ((z + 1) * (Real.log (𝐍 E (a : E)) : ℂ)) =
        Complex.exp ((s + 1) * (Real.log (𝐍 E (a : E)) : ℂ)) *
          Complex.exp ((z - s) * (Real.log (ρ g) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination ((χ a : ℂ) * (μ ((ratio F a)⁻¹) : ℂ) * v g) * key
  · simp only [lift]
    fun_prop
  · funext g
    simp [lift]

/-- The largest normalized absolute value of an entry of the last row. -/
private def rowMax (g : group F E) : ℝ :=
  max (𝐍 E ((g.val : Mat) 2 0)) (max (𝐍 E ((g.val : Mat) 2 1)) (𝐍 E ((g.val : Mat) 2 2)))

private theorem rowMax_law (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E) :
    rowMax (m F E a * n b c * g) = (𝐍 E a)⁻¹ * rowMax g := by
  have h : ∀ j, 𝐍 E (((m F E a * n b c * g).val : Mat) 2 j) =
      (𝐍 E a)⁻¹ * 𝐍 E ((g.val : Mat) 2 j) :=
    fun j => by rw [last_row, map_mul, map_inv₀, abs_conjugation]
  have h0 : 0 ≤ (𝐍 E a)⁻¹ := inv_nonneg.mpr (AbsoluteValue.nonneg _ _)
  simp only [rowMax, h, mul_max_of_nonneg _ _ h0]

private theorem rowMax_pos (g : group F E) : 0 < rowMax g := by
  by_contra hle
  push Not at hle
  have h : ∀ j, (g.val : Mat) 2 j = 0 := by
    intro j
    have hj : 𝐍 E ((g.val : Mat) 2 j) ≤ rowMax g := by
      fin_cases j
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact (AbsoluteValue.nonpos_iff _).mp (hj.trans hle)
  exact last_row_ne_zero g ⟨h 0, h 1, h 2⟩

private theorem rowMax_eventually (g0 : group F E) : ∀ᶠ g in 𝓝 g0, rowMax g = rowMax g0 := by
  set M := rowMax g0
  have hM := rowMax_pos g0
  have hle : ∀ j, 𝐍 E ((g0.val : Mat) 2 j) ≤ M := by
    intro j
    fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hev : ∀ j, ∀ᶠ g in 𝓝 g0, 𝐍 E ((g.val : Mat) 2 j) ≤ M ∧
      (𝐍 E ((g0.val : Mat) 2 j) = M → 𝐍 E ((g.val : Mat) 2 j) = M) := fun j =>
    ((continuous_entry (F := F) (E := E) 2 j).tendsto g0).eventually
      (abs_eventually_le hM (hle j))
  filter_upwards [hev 0, hev 1, hev 2] with g e0 e1 e2
  apply le_antisymm (max_le e0.1 (max_le e1.1 e2.1))
  rcases max_choice (𝐍 E ((g0.val : Mat) 2 0))
    (max (𝐍 E ((g0.val : Mat) 2 1)) (𝐍 E ((g0.val : Mat) 2 2))) with h | h
  · rw [← e0.2 h.symm]
    exact le_max_left _ _
  · rcases max_choice (𝐍 E ((g0.val : Mat) 2 1)) (𝐍 E ((g0.val : Mat) 2 2)) with h' | h'
    · rw [← e1.2 (h.trans h').symm]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [← e2.2 (h.trans h').symm]
      exact (le_max_right _ _).trans (le_max_right _ _)

/-- Every vector of `I(z, χ, μ)` is the value at `z` of an entire family. -/
private theorem exists_lift {z : ℂ} {v : group F E → ℂ} (hv : v ∈ induced z χ μ) :
    ∃ f, IsEntireSection χ μ f ∧ f z = v :=
  ⟨_, lift_isEntireSection hv rowMax_law (fun g _ => rowMax_pos g)
    (fun g _ => rowMax_eventually g)⟩

/-- The tensor data on the open cell come from an entire family. -/
private theorem exists_test (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) :
    ∃ f, IsEntireSection χ μ f ∧ ∀ s, IsTestSection s χ μ φ h (f s) := by
  have hv := sec_mem 0 χ μ φ h
  have hρ : ∀ (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E),
      𝐍 E (((m F E a * n b c * g).val : Mat) 2 0) = (𝐍 E a)⁻¹ * 𝐍 E ((g.val : Mat) 2 0) :=
    fun a b c g => by rw [last_row, map_mul, map_inv₀, abs_conjugation]
  have h20 : ∀ g, sec 0 χ μ φ h g ≠ 0 → (g.val : Mat) 2 0 ≠ 0 := by
    intro g hg h0
    apply hg
    simp only [sec, h0, lw_zero, zero_mul]
  obtain ⟨hE, -⟩ := lift_isEntireSection (ρ := fun g => 𝐍 E ((g.val : Mat) 2 0)) hv hρ
    (fun g hg => (AbsoluteValue.pos_iff _).mpr (h20 g hg))
    (fun g hg => ((continuous_entry (F := F) (E := E) 2 0).tendsto g).eventually
      (abs_eventually_eq (h20 g hg)))
  refine ⟨_, hE, fun s => ⟨hE.1 s, fun b c => ?_⟩⟩
  have hc := sec_cell 0 χ μ φ h b c
  unfold cell at hc ⊢
  rw [← hc]
  simp only [lift, mul_one, (cell_row (F := F) b c).1, map_one, Real.log_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

end Lift

section Support

variable {F : Type u} {E : Type v}
  [Field F] [TopologicalSpace F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [IsModuleTopology F E]
  {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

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

/-- Near the identity, `w n(ξ, η) w` lies where a locally constant function keeps its value
at the identity. -/
private theorem exists_small {X : Type*} {k : group F E → X} (hk : IsLocallyConstant k) :
    ∃ γ : ValueGroupWithZero E, γ ≠ 0 ∧ γ ≤ 1 ∧ ∀ (ξ : E) (η : TraceZero F E),
      valuation E ξ < γ → valuation E η.val < γ → k (w F E * n ξ η * w F E) = k 1 := by
  have ht : Tendsto (fun p : E × TraceZero F E => w F E * n p.1 p.2 * w F E)
      (𝓝 ((0 : E), (0 : TraceZero F E))) (𝓝 1) := by
    have hc : Continuous (fun p : E × TraceZero F E => w F E * n p.1 p.2 * w F E) :=
      (continuous_const.mul continuous_n).mul continuous_const
    have h := hc.tendsto ((0 : E), (0 : TraceZero F E))
    simpa only [n_zero, mul_one, w_mul_w] using h
  have hev := ht.eventually (hk.eventually_eq 1)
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

private theorem cell_eq_zero_of_small {s : ℂ} {k : group F E → ℂ} (hk : k ∈ induced s χ μ)
    {γ : ValueGroupWithZero E}
    (hγ : ∀ (ξ : E) (η : TraceZero F E), valuation E ξ < γ → valuation E η.val < γ →
      k (w F E * n ξ η * w F E) = 0)
    (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y)
    (hξ : valuation E (-x / (a : E)) < γ)
    (hη : valuation E (-y.val / ((a : E) * σ (a : E))) < γ) :
    cell k 1 x y = 0 := by
  unfold cell
  rw [cell_factor x y a ha 1, mul_one, w_inv, hk.2,
    hγ _ _ hξ (by rw [central_coordinate]; exact hη), mul_zero]

/-- A bound, depending only on `γ`, for the open-cell support of a section vanishing on
`w n(ξ, η) w` for `|ξ|, |η| < γ`. -/
private theorem cell_bound {γ : ValueGroupWithZero E} (hγ1 : γ ≤ 1) {s : ℂ}
    {k : group F E → ℂ} (hk : k ∈ induced s χ μ)
    (hγ : ∀ (ξ : E) (η : TraceZero F E), valuation E ξ < γ → valuation E η.val < γ →
      k (w F E * n ξ η * w F E) = 0) (x : E) (y : TraceZero F E) (hxy : cell k 1 x y ≠ 0) :
    γ * γ * valuation E (2 : E) * valuation E (2 : E) * valuation E x ≤ 1 ∧
      γ * γ * valuation E (2 : E) * valuation E (2 : E) * valuation E y.val ≤ 1 := by
  have h21 := valuation_two_le_one (E := E)
  have hc1 : γ * γ * valuation E (2 : E) ≤ 1 := mul_le_one' (mul_le_one' hγ1 hγ1) h21
  have hca : γ * γ * valuation E (2 : E) * valuation E (pivot x y) ≤ 1 := by
    by_cases ha0 : pivot x y = 0
    · rw [ha0, map_zero, mul_zero]
      exact zero_le_one' _
    have hva : valuation E (pivot x y) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
    have hσa : valuation E (σ (pivot x y)) = valuation E (pivot x y) := valuation_conj _
    by_contra hcon
    apply hxy
    refine cell_eq_zero_of_small hk hγ x y (Units.mk0 (pivot x y) ha0) rfl ?_ ?_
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

/-- Functions in the induced space are left invariant under the unipotent radical. -/
private theorem left_n {s : ℂ} {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E)
    (c : TraceZero F E) (g : group F E) : f (n b c * g) = f g := by
  have h := hf.2 1 b c g
  rw [m_one, one_mul] at h
  rw [h]
  simp [TateRecovery.absPower]

private theorem rightN_mem {s : ℂ} {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (b : E)
    (c : TraceZero F E) : rightN b c f ∈ induced s χ μ := by
  refine ⟨hf.1.comp_continuous (continuous_id.mul continuous_const), fun a d e g => ?_⟩
  change f (m F E a * n d e * g * n b c) = _ * f (g * n b c)
  rw [mul_assoc (m F E a * n d e), hf.2]

/-- For an entire family the differences of right translates by `n(u, 0)` have open-cell
restrictions supported in one compact set for all parameters. -/
private theorem uniform_support {f : ℂ → group F E → ℂ} (hf : IsEntireSection χ μ f) (u : E) :
    ∃ C : Set (E × TraceZero F E), IsCompact C ∧ ∀ p ∉ C,
      (fun s => cell (rightN u 0 (f s) - f s) 1 p.1 p.2) = 0 := by
  set K : group F E → ℂ → ℂ := fun g s => f s (g * n u 0) - f s g with hKdef
  have hK : IsLocallyConstant K :=
    (hf.2.1.comp_continuous (continuous_id.mul continuous_const)).sub hf.2.1
  have hK1 : K 1 = 0 := by
    funext s
    simp only [hKdef, one_mul, Pi.zero_apply]
    rw [← mul_one (n u 0), left_n (hf.1 s), sub_self]
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_small hK
  set d := γ * γ * valuation E (2 : E) * valuation E (2 : E) with hd
  have h2 : valuation E (2 : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hd0 : d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hγ0 hγ0) h2) h2
  refine ⟨_, (IsNonarchimedeanLocalField.isCompact_closedBall E d⁻¹).prod
    (isCompact_traceZero_ball (F := F) d⁻¹), fun p hp => ?_⟩
  funext s
  by_contra hne
  apply hp
  have hmem : rightN u 0 (f s) - f s ∈ induced s χ μ :=
    Submodule.sub_mem _ (rightN_mem (hf.1 s) u 0) (hf.1 s)
  have hsmall : ∀ (ξ : E) (η : TraceZero F E), valuation E ξ < γ → valuation E η.val < γ →
      (rightN u 0 (f s) - f s) (w F E * n ξ η * w F E) = 0 := by
    intro ξ η h1 h2
    have := congrFun ((hγ ξ η h1 h2).trans hK1) s
    exact this
  obtain ⟨h1, h2⟩ := cell_bound hγ1 hmem hsmall p.1 p.2 hne
  exact ⟨le_inv_of_mul_le_one hd0 h1, le_inv_of_mul_le_one hd0 h2⟩

end Support

section Integral

variable {F : Type u} {E : Type v}
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E))

private theorem line_topology' :
    LocallyCompactSpace (TraceZero F E) ∧ SecondCountableTopology (TraceZero F E) := by
  obtain ⟨d, hd, hd'⟩ := exists_ne_zero_add_conjugation_eq_zero F E
  let δ : TraceZero F E := ⟨d, hd'⟩
  let e := lineMapEquiv δ (fun h => hd (congrArg Subtype.val h))
  exact ⟨e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace,
    e.symm.toHomeomorph.secondCountableTopology⟩

/-- A continuous function with compact support on `E × E₀` gives integrable inner and outer
integrands for the Whittaker integral. -/
private theorem integrable_of_compact {φ : E × TraceZero F E → ℂ} (hφ : Continuous φ)
    {C : Set (E × TraceZero F E)} (hC : IsCompact C) (hφC : ∀ p ∉ C, φ p = 0) :
    (∀ b, Integrable (fun c => φ (b, c) * ψE.complex (-b)) dy.measure) ∧
      Integrable (fun b => ∫ c, φ (b, c) * ψE.complex (-b) ∂dy.measure) dx.measure := by
  obtain ⟨_, _⟩ := line_topology' (F := F) (E := E)
  refine ⟨fun b => ?_, ?_⟩
  · refine ((hφ.comp (Continuous.prodMk_right b)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hC.image continuous_snd) fun c hc => hφC _ fun hm =>
        hc ⟨_, hm, rfl⟩)).mul_const _
  · have hprod : Integrable (fun p : E × TraceZero F E => φ p * ψE.complex (-p.1))
        (dx.measure.prod dy.measure) :=
      (hφ.mul (ψE.continuous_complex.comp (continuous_neg.comp continuous_fst))
        ).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hC fun p hp => by
          simp only [Pi.mul_apply, Function.comp_apply, hφC p hp, zero_mul])
    exact hprod.integral_prod_left

/-- The Whittaker integral of a locally constant family with compact support in the open
cell coordinates is a finite combination of the members of the family. -/
private theorem differentiable_integral {G : E × TraceZero F E → ℂ → ℂ}
    (hG : IsLocallyConstant G) {C : Set (E × TraceZero F E)} (hC : IsCompact C)
    (hGC : ∀ p ∉ C, G p = 0) (hd : ∀ p, Differentiable ℂ (G p)) :
    Differentiable ℂ
      (fun s => ∫ b, ∫ c, G (b, c) s * ψE.complex (-b) ∂dy.measure ∂dx.measure) := by
  classical
  have := isCompact_iff_compactSpace.mp hC
  have hfin : (Set.range G).Finite := by
    have h1 := (hG.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite
    refine (h1.union (Set.finite_singleton 0)).subset ?_
    rintro _ ⟨p, rfl⟩
    by_cases hp : p ∈ C
    · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
    · exact Or.inr (hGC p hp)
  set T := hfin.toFinset.filter (· ≠ 0) with hT
  let e : (ℂ → ℂ) → E × TraceZero F E → ℂ := fun g p => if G p = g then 1 else 0
  have he_cont : ∀ g, Continuous (e g) := fun g =>
    (hG.comp (fun h => if h = g then (1 : ℂ) else 0)).continuous
  have he_supp : ∀ g ∈ T, ∀ p ∉ C, e g p = 0 := by
    intro g hg p hp
    have hg0 : g ≠ 0 := (Finset.mem_filter.mp hg).2
    simp [e, hGC p hp, Ne.symm hg0]
  have hdecomp : ∀ p s, G p s = ∑ g ∈ T, g s * e g p := by
    intro p s
    simp only [e, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hp
    · rfl
    · have h0 : G p = 0 := by
        by_contra h0
        exact hp (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨p, rfl⟩, h0⟩)
      rw [h0, Pi.zero_apply]
  have hint := fun g (hg : g ∈ T) => integrable_of_compact ψE dx dy (he_cont g) hC (he_supp g hg)
  have hdT : ∀ g ∈ T, Differentiable ℂ g := by
    intro g hg
    obtain ⟨p, rfl⟩ := hfin.mem_toFinset.mp (Finset.mem_filter.mp hg).1
    exact hd p
  have heq : (fun s => ∫ b, ∫ c, G (b, c) s * ψE.complex (-b) ∂dy.measure ∂dx.measure) =
      fun s => ∑ g ∈ T, g s *
        ∫ b, ∫ c, e g (b, c) * ψE.complex (-b) ∂dy.measure ∂dx.measure := by
    funext s
    have hin : ∀ b, ∫ c, G (b, c) s * ψE.complex (-b) ∂dy.measure =
        ∑ g ∈ T, g s * ∫ c, e g (b, c) * ψE.complex (-b) ∂dy.measure := by
      intro b
      have hpt : (fun c => G (b, c) s * ψE.complex (-b)) =
          fun c => ∑ g ∈ T, g s * (e g (b, c) * ψE.complex (-b)) := by
        funext c
        rw [hdecomp, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => mul_assoc _ _ _
      rw [hpt, integral_finsetSum _ fun g hg => ((hint g hg).1 b).const_mul (g s)]
      exact Finset.sum_congr rfl fun g _ => integral_const_mul _ _
    simp_rw [hin]
    rw [integral_finsetSum _ fun g hg => (hint g hg).2.const_mul (g s)]
    exact Finset.sum_congr rfl fun g _ => integral_const_mul _ _
  rw [heq]
  exact Differentiable.fun_sum fun g hg => (hdT g hg).mul_const _

end Integral

end EntireSectionProof

open EntireSectionProof in
/-- AGIKMS §2.7, p. 60: entire lifts through arbitrary vectors and through tensor data on the
open cell, and the holomorphic continuation of the Whittaker integral along entire families,
equal to the iterated integral on `Re s > 0`. -/
theorem entireSection (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    EntireSectionStatement F E := by
  intro χ μ hχ hμ
  refine ⟨fun z v hv => exists_lift hv, fun φ h => exists_test φ h,
    fun ψE dx dy u hu f hf => ⟨?_, fun s hs => ?_⟩⟩
  · obtain ⟨C, hC, hGC⟩ := uniform_support hf u
    have hG : IsLocallyConstant
        (fun p : E × TraceZero F E => fun s => cell (rightN u 0 (f s) - f s) 1 p.1 p.2) := by
      have hK : IsLocallyConstant (fun g : group F E => fun s => f s (g * n u 0) - f s g) :=
        (hf.2.1.comp_continuous (continuous_id.mul continuous_const)).sub hf.2.1
      exact hK.comp_continuous ((continuous_const.mul continuous_n).mul continuous_const)
    have hd : ∀ p : E × TraceZero F E,
        Differentiable ℂ (fun s => cell (rightN u 0 (f s) - f s) 1 p.1 p.2) := fun p =>
      (hf.2.2 _).sub (hf.2.2 _)
    exact (differentiable_integral ψE dx dy hG hC hGC hd).div_const _
  · have hmem := hf.1 s
    have hJ := jacquet F E dx dy χ μ hχ hμ s
    obtain ⟨_, _⟩ := line_topology' (F := F) (E := E)
    have hI : Integrable (fun b => ∫ c, cell (f s) 1 b c ∂dy.measure) dx.measure :=
      ((hJ.2 hs).1 _ hmem 1).integral_prod_left
    have hint : WhittakerIntegrable ψE dx dy (f s) := by
      refine ⟨fun b => hJ.1 (by linarith) _ hmem 1 b, ?_⟩
      have h : (fun b => ∫ c, cell (f s) 1 b c * ψE.complex (-b) ∂dy.measure) =
          fun b => (∫ c, cell (f s) 1 b c ∂dy.measure) * ψE.complex (-b) :=
        funext fun b => integral_mul_const _ _
      rw [h]
      refine hI.norm.mono' (hI.aestronglyMeasurable.mul
        (ψE.continuous_complex.comp continuous_neg).aestronglyMeasurable) (ae_of_all _ fun b => ?_)
      simp only [norm_mul, UnitaryAdditiveCharacter.norm_complex, mul_one, le_refl]
    obtain ⟨Ω, -, -, -, hΩ⟩ := whittakerStatement F E ψE dx dy χ μ hχ hμ s
    obtain ⟨h1, h2⟩ := hΩ (f s) hmem
    exact ⟨hint, by rw [← (h2 u hu).2, h1 hint]⟩

end Langlands.Endoscopy.SU21
