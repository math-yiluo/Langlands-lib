import Langlands.Representation.RealReductive.UnitaryCartan.EllipticWeylFormula
import Langlands.Representation.RealReductive.UnitaryCartan.CharacterDecay

/-!
# The Schur coefficients of the stable orbital integral on the diagonal torus

For `G = productUnitaryGroup ι n p`, a Haar measure `μG`, `c > 0`, a test function `f` and the
stable orbital integral `SO = torusStableOrbital p μG c f` on the diagonal torus, and assuming
the existence of stable class measures at regular points
(`UnitaryRegularStableClassMeasuresStatement ι n p`), this file proves that
`θ ↦ |V(θ)|² SO(θ)` is integrable on the period box `[0, 2π)^{ι × Fin n}`. When `f` moreover has
the smooth non-elliptic coefficient vanishing property (`HasSmoothNonEllipticCoeffVanishing`), the
Schur coefficients of this function are the coefficients of `f` against the Jacobi–Trudi class
functions `χ_μ = unitaryCharacter ι n p μ`, for every integral family `μ`:
`∫_box |V|² SO · conj(s_μ) = (|W| / c) ∫_G f · conj(χ_μ)`.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open Langlands.TraceFormula
open scoped Topology ContDiff ENNReal

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "E" => TorusAngles ι n
local notation "W" => UnitaryWeylGroup ι n
local notation "V" => vandermonde ι n
local notation "G" => productUnitaryGroup ι n p
local notation "K" p:max =>
  (Nat.card (Subtype fun w : W => w ∈ signatureWeylSubgroup (n := n) p) : ℂ)

/-! ### A nonnegative majorant of a test function -/

omit [DecidableEq ι] in
/-- Every test function is dominated by a real-valued test function. -/
theorem IsTestFunction.exists_real_majorant {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : G → ℝ, IsTestFunction ι n p (fun g => (F g : ℂ)) ∧ ∀ g, ‖f g‖ ≤ F g := by
  have hfc : Continuous f := hf.continuous
  obtain ⟨hcs, -⟩ := hf
  set u : G → (ι → Fin n → Fin n → ℂ) := fun g i a b => unitaryMatrices ι n p g i a b with hu
  have hue : Topology.IsClosedEmbedding u := isClosedEmbedding_unitaryMatrices
  obtain ⟨B, hB⟩ := hfc.bounded_above_of_compact_support hcs
  obtain ⟨R, hR⟩ := (hcs.isCompact.image hue.continuous).isBounded.subset_closedBall 0
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  let φ : ContDiffBump (0 : ι → Fin n → Fin n → ℂ) :=
    ⟨max R 0 + 1, max R 0 + 2, by linarith, by linarith⟩
  refine ⟨fun g => max B 0 * φ (u g),
    ⟨?_, fun x => ((max B 0 * φ x : ℝ) : ℂ), ?_, fun g => rfl⟩, ?_⟩
  · have h1 : HasCompactSupport fun x => ((max B 0 * φ x : ℝ) : ℂ) := by
      refine φ.hasCompactSupport.mono fun x hx => ?_
      intro h
      apply hx
      simp [h]
    exact h1.comp_isClosedEmbedding hue
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff)
  · intro g
    show ‖f g‖ ≤ max B 0 * φ (u g)
    by_cases hg : g ∈ tsupport f
    · have hmem : u g ∈ Metric.closedBall (0 : ι → Fin n → Fin n → ℂ) φ.rIn := by
        have := hR (mem_image_of_mem u hg)
        rw [Metric.mem_closedBall] at this ⊢
        show dist (u g) 0 ≤ max R 0 + 1
        linarith [le_max_left R 0]
      rw [φ.one_of_mem_closedBall hmem, mul_one]
      exact (hB g).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero]
      exact mul_nonneg (le_max_right _ _) φ.nonneg

/-! ### The stable orbital integral as a Weyl average -/

/-- At regular angles, `torusStableOrbital` is `K_p⁻¹` times the sum over the Weyl group of the
normalized group integrals `I(wθ) / (c (2π)^N)` at the Weyl translates. -/
theorem torusStableOrbital_eq_sum (μG : Measure G) (c : ℝ) (f : G → ℂ) {θ : E}
    (hθ : V θ ≠ 0) :
    torusStableOrbital p μG c f θ = (K p)⁻¹ * ∑ w : W,
      torusOrbitGroupIntegral μG f (permuteUnitaryAngles w θ) /
        ((c * (2 * Real.pi) ^ (Fintype.card ι * n) : ℝ) : ℂ) := by
  rw [torusStableOrbital, unitaryWeylAlternatingSum, mul_inv, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [unitaryNormalizedOrbital, vandermonde_permuteUnitaryAngles]
  have hs := unitaryWeylSign_ne_zero w
  field_simp

omit [DecidableEq ι] in
/-- At regular angles, the orbit integrand `g ↦ h(g⁻¹ t_θ g)` of a continuous compactly
supported function is integrable. -/
theorem integrable_torusOrbit {μG : Measure G} [IsFiniteMeasureOnCompacts μG] {h : G → ℂ}
    (hc : Continuous h) (hcs : HasCompactSupport h) {θ : E} (hθ : V θ ≠ 0) :
    Integrable (fun g : G => h (g⁻¹ * torusPoint ι n p θ * g)) μG := by
  obtain ⟨Kc, hK, hsub⟩ := exists_compact_unitary_orbit_support (p := p) isCompact_singleton
    (fun θ' hθ' => by
      rw [mem_singleton_iff.1 hθ']
      exact (unitaryVandermonde_ne_zero_iff θ).1 hθ) hcs
  have hcont : Continuous fun g : G => h (g⁻¹ * torusPoint ι n p θ * g) :=
    hc.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  exact hcont.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (hsub θ rfl))

/-- `torusStableOrbital` vanishes at the angles with `V(θ) = 0`. -/
theorem torusStableOrbital_eq_zero {μG : Measure G} {c : ℝ} {f : G → ℂ} {θ : E} (hθ : V θ = 0) :
    torusStableOrbital p μG c f θ = 0 := by
  simp [torusStableOrbital, hθ]

/-- For a nonnegative real test function `F`, `torusStableOrbital` at regular angles is the real
number `K_p⁻¹ ∑_w (∫_G F(g⁻¹ t_{wθ} g) dμG) / (c (2π)^N)`. -/
theorem torusStableOrbital_ofReal_eq (μG : Measure G) (c : ℝ) (F : G → ℝ) {θ : E}
    (hθ : V θ ≠ 0) :
    torusStableOrbital p μG c (fun g => (F g : ℂ)) θ =
      (((Nat.card (Subtype fun w : W => w ∈ signatureWeylSubgroup (n := n) p) : ℝ)⁻¹ *
        ∑ w : W, (∫ g, F (g⁻¹ * torusPoint ι n p (permuteUnitaryAngles w θ) * g) ∂μG) /
          (c * (2 * Real.pi) ^ (Fintype.card ι * n)) : ℝ) : ℂ) := by
  rw [torusStableOrbital_eq_sum _ _ _ hθ]
  simp only [torusOrbitGroupIntegral, integral_complex_ofReal]
  push_cast
  rfl

omit [DecidableEq ι] in
private theorem integrable_torusOrbit_real {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {F : G → ℝ} (hF : IsTestFunction ι n p (fun g => (F g : ℂ))) (hF0 : ∀ g, 0 ≤ F g) {θ : E}
    (hθ : V θ ≠ 0) :
    Integrable (fun g : G => F (g⁻¹ * torusPoint ι n p θ * g)) μG := by
  have h1 := (integrable_torusOrbit (μG := μG) hF.continuous hF.1 hθ).norm
  refine h1.congr (Eventually.of_forall fun g => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0 _)]

/-- For a nonnegative real test function `F`, `torusStableOrbital` is real and nonnegative at
every angle. -/
theorem torusStableOrbital_ofReal_re {μG : Measure G} {c : ℝ}
    (hc : 0 < c) {F : G → ℝ} (hF0 : ∀ g, 0 ≤ F g) (θ : E) :
    torusStableOrbital p μG c (fun g => (F g : ℂ)) θ =
        ((torusStableOrbital p μG c (fun g => (F g : ℂ)) θ).re : ℂ) ∧
      0 ≤ (torusStableOrbital p μG c (fun g => (F g : ℂ)) θ).re := by
  by_cases hθ : V θ = 0
  · simp [torusStableOrbital_eq_zero hθ]
  · rw [torusStableOrbital_ofReal_eq μG c F hθ, Complex.ofReal_re]
    refine ⟨rfl, mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun w _ => ?_)⟩
    exact div_nonneg (integral_nonneg fun g => hF0 _) (by positivity)

/-- A real majorant `F` of `f` gives the majorant `SO_F` of the stable orbital integral of `f`
at regular angles. -/
theorem norm_torusStableOrbital_le {μG : Measure G} [IsFiniteMeasureOnCompacts μG] {c : ℝ}
    (hc : 0 < c) {f : G → ℂ} {F : G → ℝ} (hF : IsTestFunction ι n p (fun g => (F g : ℂ)))
    (hfF : ∀ g, ‖f g‖ ≤ F g) {θ : E} (hθ : V θ ≠ 0) :
    ‖torusStableOrbital p μG c f θ‖ ≤ (torusStableOrbital p μG c (fun g => (F g : ℂ)) θ).re := by
  have hF0 : ∀ g, 0 ≤ F g := fun g => (norm_nonneg _).trans (hfF g)
  have hC0 : 0 < c * (2 * Real.pi) ^ (Fintype.card ι * n) := by positivity
  rw [torusStableOrbital_ofReal_eq μG c F hθ, Complex.ofReal_re, torusStableOrbital_eq_sum _ _ _ hθ,
    norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC0.le]
  gcongr
  exact norm_integral_le_of_norm_le
    (integrable_torusOrbit_real hF hF0 ((vandermonde_ne_zero_permute_iff w θ).2 hθ))
    (Eventually.of_forall fun g => hfF _)

/-! ### Cutoffs away from the singular coefficients -/

omit [DecidableEq ι] in
/-- Continuous cutoffs `0 ≤ ρ_j ≤ 1` whose topological supports avoid the coefficient families
with a repeated root, and which tend to `1` at every other coefficient family. -/
theorem exists_regular_cutoffs : ∃ ρ : ℕ → (ι → Fin n → ℂ) → ℝ,
    (∀ j, Continuous (ρ j)) ∧ (∀ j z, 0 ≤ ρ j z) ∧ (∀ j z, ρ j z ≤ 1) ∧
    (∀ j, Disjoint (tsupport (ρ j)) (singularCoeffs ι n)) ∧
    ∀ z ∉ singularCoeffs ι n, Tendsto (fun j => ρ j z) atTop (𝓝 1) := by
  have hUo : IsOpen (singularCoeffs ι n)ᶜ := isClosed_singularCoeffs.isOpen_compl
  obtain ⟨b, hbs, hbd, hbr⟩ := hUo.exists_contDiff_support_eq (n := ⊤)
  have hb0 : ∀ z, 0 ≤ b z := fun z => (hbr (mem_range_self z)).1
  refine ⟨fun j z => Real.smoothTransition (2 * ((j : ℝ) + 1) * b z - 1), fun j => ?_,
    fun j z => Real.smoothTransition.nonneg _, fun j z => Real.smoothTransition.le_one _,
    fun j => ?_, fun z hz => ?_⟩
  · exact Real.smoothTransition.continuous.comp
      ((continuous_const.mul hbd.continuous).sub continuous_const)
  · have hpos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
    have hsub : Function.support (fun z => Real.smoothTransition (2 * ((j : ℝ) + 1) * b z - 1)) ⊆
        {z | 1 / (2 * ((j : ℝ) + 1)) ≤ b z} := by
      intro z hz
      by_contra hlt
      simp only [mem_ofPred_eq, not_le] at hlt
      apply hz
      apply Real.smoothTransition.zero_of_nonpos
      rw [lt_div_iff₀ hpos] at hlt
      linarith
    rw [Set.disjoint_left]
    intro z hz hzs
    have hz' := closure_minimal hsub (isClosed_le continuous_const hbd.continuous) hz
    have hpos' : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    have hbz : z ∈ Function.support b := (lt_of_lt_of_le hpos' hz').ne'
    rw [hbs] at hbz
    exact hbz hzs
  · have hbpos : 0 < b z := by
      have : z ∈ Function.support b := by rw [hbs]; exact hz
      exact lt_of_le_of_ne (hb0 _) (Ne.symm this)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / b z)
    rw [div_lt_iff₀ hbpos] at hN
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : 1 ≤ 2 * ((j : ℝ) + 1) * b z - 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hj' hbpos.le]
    exact (Real.smoothTransition.one_of_one_le h1).symm

omit [DecidableEq ι] in
/-- Cutoffs tending to `1` off the singular coefficients make `ρ_j(χ(t_θ)) |V(θ)|² Y` tend to
`|V(θ)|² Y` for every angle `θ`. -/
theorem tendsto_cutoff_mul_vandermonde_sq {ρ : ℕ → (ι → Fin n → ℂ) → ℝ}
    (hρ : ∀ z ∉ singularCoeffs ι n, Tendsto (fun j => ρ j z) atTop (𝓝 1)) (θ : E) (Y : ℂ) :
    Tendsto (fun j => (ρ j (charpolyCoeffs ι n p (torusPoint ι n p θ)) : ℂ) *
        (((‖V θ‖ ^ 2 : ℝ) : ℂ) * Y)) atTop (𝓝 (((‖V θ‖ ^ 2 : ℝ) : ℂ) * Y)) := by
  by_cases hθ : V θ = 0
  · simp [hθ]
  · have hz : charpolyCoeffs ι n p (torusPoint ι n p θ) ∉ singularCoeffs ι n := by
      rw [charpolyCoeffs_mem_singularCoeffs_iff, not_not]
      exact (isRegularPoint_torusPoint_iff p θ).2 hθ
    have h := ((Complex.continuous_ofReal.tendsto _).comp (hρ _ hz)).mul_const
      (((‖V θ‖ ^ 2 : ℝ) : ℂ) * Y)
    simpa only [Function.comp_apply, Complex.ofReal_one, one_mul] using h

/-! ### Integrability of `|V|² SO` on the period box -/

/-- **Integrability.** Assume statement (i) (existence of stable class measures at regular
points). For a Haar measure `μG`, `0 < c` and a test function `f`, the function
`θ ↦ |V(θ)|² SO(θ)` is integrable on the period box, where `SO = torusStableOrbital p μG c f`. -/
theorem integrableOn_vandermonde_sq_mul_torusStableOrbital
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    (μG : Measure G) [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    IntegrableOn (fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ)
      (unitaryAngleBox ι n) := by
  obtain ⟨F, hF, hfF⟩ := hf.exists_real_majorant
  have hF0 : ∀ g, 0 ≤ F g := fun g => (norm_nonneg _).trans (hfF g)
  obtain ⟨ρ, hρc, hρ0, hρ1, hρs, hρlim⟩ := exists_regular_cutoffs (ι := ι) (n := n)
  obtain ⟨S, hS⟩ : ∃ S : E → ℝ,
      S = fun θ => (torusStableOrbital p μG c (fun g => (F g : ℂ)) θ).re := ⟨_, rfl⟩
  have hSreal : ∀ θ, torusStableOrbital p μG c (fun g => (F g : ℂ)) θ = (S θ : ℂ) := fun θ => by
    rw [hS]; exact (torusStableOrbital_ofReal_re hc hF0 θ).1
  have hS0 : ∀ θ, 0 ≤ S θ := fun θ => by
    rw [hS]; exact (torusStableOrbital_ofReal_re hc hF0 θ).2
  have hΘc : ∀ j, Continuous fun z => (ρ j z : ℂ) := fun j =>
    Complex.continuous_ofReal.comp (hρc j)
  have hΘs : ∀ j, Disjoint (tsupport fun z => (ρ j z : ℂ)) (singularCoeffs ι n) := fun j =>
    (hρs j).mono_left (tsupport_comp_subset Complex.ofReal_zero (ρ j))
  -- the truncated majorants
  obtain ⟨h, hh⟩ : ∃ h : ℕ → E → ℝ, h = fun j θ =>
      ρ j (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ‖V θ‖ ^ 2 * S θ := ⟨_, rfl⟩
  have hh0 : ∀ j θ, 0 ≤ h j θ := fun j θ => by
    rw [hh]; exact mul_nonneg (mul_nonneg (hρ0 _ _) (sq_nonneg _)) (hS0 θ)
  have hhW : ∀ j, torusWeylIntegrand μG c (fun g => (F g : ℂ)) (fun z => (ρ j z : ℂ)) =
      fun θ => (h j θ : ℂ) := by
    intro j
    funext θ
    rw [torusWeylIntegrand, hSreal θ, hh]
    push_cast
    ring
  have hFint : Integrable F μG := by
    have h1 := (hF.continuous.integrable_of_hasCompactSupport (μ := μG) hF.1).norm
    refine h1.congr (Eventually.of_forall fun g => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
  have hFc : Continuous F :=
    (Complex.continuous_re.comp hF.continuous).congr fun g => by simp
  have hhint : ∀ j, IntegrableOn (h j) (unitaryAngleBox ι n) := by
    intro j
    have h1 := (ellipticWeylFormula hexist μG hc (hΘc j) (hΘs j) hF).1
    rw [hhW j] at h1
    refine h1.norm.congr (Eventually.of_forall fun θ => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh0 j θ)]
  have hhle : ∀ j, ∫ θ in unitaryAngleBox ι n, h j θ ≤
      (Fintype.card W : ℝ) / c * ∫ g, F g ∂μG := by
    intro j
    have h1 := (ellipticWeylFormula hexist μG hc (hΘc j) (hΘs j) hF).2
    rw [hhW j, integral_complex_ofReal] at h1
    have h2 : ∫ g in {g : G | IsEllipticPoint ι n p g}, (F g : ℂ) *
        (ρ j (charpolyCoeffs ι n p g) : ℂ) ∂μG =
        ((∫ g in {g : G | IsEllipticPoint ι n p g}, F g * ρ j (charpolyCoeffs ι n p g) ∂μG : ℝ) :
          ℂ) := by
      rw [← integral_complex_ofReal]
      push_cast
      rfl
    rw [h2] at h1
    have h3 : (∫ g in {g : G | IsEllipticPoint ι n p g}, F g * ρ j (charpolyCoeffs ι n p g) ∂μG) =
        c / (Fintype.card W : ℝ) * ∫ θ in unitaryAngleBox ι n, h j θ := by
      exact_mod_cast h1
    have hmeas : Continuous fun g : G => F g * ρ j (charpolyCoeffs ι n p g) :=
      hFc.mul ((hρc j).comp continuous_charpolyCoeffs)
    have hint : Integrable (fun g : G => F g * ρ j (charpolyCoeffs ι n p g)) μG :=
      hFint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 g) (hρ0 _ _))]
        exact mul_le_of_le_one_right (hF0 g) (hρ1 _ _))
    have h4 : (∫ g in {g : G | IsEllipticPoint ι n p g}, F g * ρ j (charpolyCoeffs ι n p g) ∂μG) ≤
        ∫ g, F g ∂μG :=
      (setIntegral_le_integral hint (Eventually.of_forall fun g =>
        mul_nonneg (hF0 g) (hρ0 _ _))).trans
        (integral_mono hint hFint fun g => mul_le_of_le_one_right (hF0 g) (hρ1 _ _))
    rw [h3] at h4
    have hcard : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc (∫ θ in unitaryAngleBox ι n, h j θ) * c =
        (c / (Fintype.card W : ℝ) * ∫ θ in unitaryAngleBox ι n, h j θ) *
          (Fintype.card W : ℝ) := by field_simp
      _ ≤ (∫ g, F g ∂μG) * (Fintype.card W : ℝ) := by gcongr
      _ = (Fintype.card W : ℝ) * ∫ g, F g ∂μG := by ring
  -- Fatou
  obtain ⟨T, hT⟩ : ∃ T : E → ℝ, T = fun θ => ‖V θ‖ ^ 2 * S θ := ⟨_, rfl⟩
  have hT0 : ∀ θ, 0 ≤ T θ := fun θ => by rw [hT]; exact mul_nonneg (sq_nonneg _) (hS0 θ)
  have hhlim : ∀ θ, Tendsto (fun j => h j θ) atTop (𝓝 (T θ)) := by
    intro θ
    have h1 := tendsto_cutoff_mul_vandermonde_sq (p := p) hρlim θ (S θ : ℂ)
    have h3 : (fun j => (ρ j (charpolyCoeffs ι n p (torusPoint ι n p θ)) : ℂ) *
        (((‖V θ‖ ^ 2 : ℝ) : ℂ) * (S θ : ℂ))) = fun j => ((h j θ : ℝ) : ℂ) := by
      funext j
      rw [hh]
      push_cast
      ring
    have h4 : ((‖V θ‖ ^ 2 : ℝ) : ℂ) * (S θ : ℂ) = ((T θ : ℝ) : ℂ) := by
      rw [hT]
      push_cast
      ring
    rw [h3, h4] at h1
    have h5 := (Complex.continuous_re.tendsto _).comp h1
    simpa only [Function.comp_def, Complex.ofReal_re] using h5
  have hTlin : ∫⁻ θ in unitaryAngleBox ι n, ENNReal.ofReal (T θ) ≤
      ENNReal.ofReal ((Fintype.card W : ℝ) / c * ∫ g, F g ∂μG) := by
    have hfat := lintegral_liminf_le' (μ := volume.restrict (unitaryAngleBox ι n))
      (f := fun j θ => ENNReal.ofReal (h j θ)) (u := atTop)
      (fun j => (hhint j).aemeasurable.ennreal_ofReal)
    have heq : ∀ θ, liminf (fun j => ENNReal.ofReal (h j θ)) atTop = ENNReal.ofReal (T θ) :=
      fun θ => ((ENNReal.continuous_ofReal.tendsto _).comp (hhlim θ)).liminf_eq
    simp only [heq] at hfat
    refine hfat.trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hhint j)
      (Eventually.of_forall fun θ => hh0 j θ)]
    exact ENNReal.ofReal_le_ofReal (hhle j)
  have hTint : IntegrableOn T (unitaryAngleBox ι n) := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun j => (hhint j).aestronglyMeasurable)
      (Eventually.of_forall hhlim), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hT0)]
    exact hTlin.trans_lt ENNReal.ofReal_lt_top
  -- the stable orbital integral of `f`
  refine Integrable.mono' hTint ?_ (Eventually.of_forall fun θ => ?_)
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun j => torusWeylIntegrand μG c f (fun z => (ρ j z : ℂ)))
      (fun j => (ellipticWeylFormula hexist μG hc (hΘc j) (hΘs j) hf).1.aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    have h1 := tendsto_cutoff_mul_vandermonde_sq (p := p) hρlim θ (torusStableOrbital p μG c f θ)
    refine h1.congr' (Eventually.of_forall fun j => ?_)
    show _ = torusWeylIntegrand μG c f (fun z => (ρ j z : ℂ)) θ
    unfold torusWeylIntegrand
    ring
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hT]
    by_cases hθ : V θ = 0
    · simp [hθ]
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [hS]
      exact norm_torusStableOrbital_le (μG := μG) hc hF hfF hθ

/-! ### The Schur coefficients of `|V|² SO` -/

/-- The coefficient `β_λ(f) = ∫_G f · conj(χ_λ) dμG` of a function `f` on `G` against the
Jacobi–Trudi class function `χ_λ = unitaryCharacter ι n p λ` of an integral family of weights
`λ`. -/
def unitaryCharacterCoeff (μG : Measure G) (f : G → ℂ) (lam : ι → Fin n → ℤ) : ℂ :=
  ∫ g, f g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG

/-- **The Schur coefficients of `|V|² SO`.** Assume statement (i) (existence of stable class
measures at regular points). For a Haar measure `μG`, `0 < c` and a test function `f` with the
smooth non-elliptic vanishing property, for every family `μ` of integral weights,
`∫_box |V(θ)|² SO(θ) conj(s_μ(θ)) dθ = (|W| / c) ∫_G f · conj(χ_μ) dμG`, where
`SO = torusStableOrbital p μG c f`, `s_μ = torusSchurValue ι n μ`, and the right side is
`(|W| / c) β_μ(f)` with `β_μ(f) = unitaryCharacterCoeff μG f μ`. -/
theorem setIntegral_vandermonde_sq_mul_torusStableOrbital_mul_conj
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    (μG : Measure G) [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c)
    {f : G → ℂ} (hf : IsTestFunction ι n p f)
    (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f) (mu : ι → Fin n → ℤ) :
    ∫ θ in unitaryAngleBox ι n, ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ *
        starRingEnd ℂ (torusSchurValue ι n mu θ) =
      ((Fintype.card W : ℂ) / (c : ℂ)) * unitaryCharacterCoeff μG f mu := by
  unfold unitaryCharacterCoeff
  obtain ⟨ρ, hρc, hρ0, hρ1, hρs, hρlim⟩ := exists_regular_cutoffs (ι := ι) (n := n)
  have hfc : Continuous f := hf.continuous
  have hχcc : Continuous (coeffCharacterConj mu) := (contDiff_coeffCharacterConj mu).continuous
  have hΘc : ∀ j, Continuous fun z => coeffCharacterConj mu z * (ρ j z : ℂ) := fun j =>
    hχcc.mul (Complex.continuous_ofReal.comp (hρc j))
  have hΘs : ∀ j, Disjoint (tsupport fun z => coeffCharacterConj mu z * (ρ j z : ℂ))
      (singularCoeffs ι n) := fun j =>
    ((hρs j).mono_left (tsupport_comp_subset Complex.ofReal_zero (ρ j))).mono_left
      (tsupport_mul_subset_right (f := coeffCharacterConj mu))
  have hEWF := fun j => ellipticWeylFormula hexist μG hc (hΘc j) (hΘs j) hf
  have hs : ∀ θ, coeffCharacterConj mu (charpolyCoeffs ι n p (torusPoint ι n p θ)) =
      starRingEnd ℂ (torusSchurValue ι n mu θ) := fun θ => by
    rw [← star_unitaryCharacter_eq, unitaryCharacter_torusPoint]
  have hW : ∀ j θ, torusWeylIntegrand μG c f (fun z => coeffCharacterConj mu z * (ρ j z : ℂ)) θ =
      (ρ j (charpolyCoeffs ι n p (torusPoint ι n p θ)) : ℂ) * (((‖V θ‖ ^ 2 : ℝ) : ℂ) *
        (torusStableOrbital p μG c f θ * starRingEnd ℂ (torusSchurValue ι n mu θ))) := by
    intro j θ
    unfold torusWeylIntegrand
    beta_reduce
    rw [hs θ]
    ring
  -- a bound for `s_μ` on the box
  have hsc : Continuous (torusSchurValue ι n mu) := by
    have h1 : torusSchurValue ι n mu =
        fun θ => coeffCharacter mu (charpolyCoeffs ι n p (torusPoint ι n p θ)) := by
      funext θ
      rw [← unitaryCharacter_torusPoint (p := p), unitaryCharacter_eq_coeffCharacter]
    rw [h1]
    exact (contDiff_coeffCharacter mu).continuous.comp continuous_charpolyCoeffs_torusPoint
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, ∀ θ ∈ unitaryAngleBox ι n, ‖torusSchurValue ι n mu θ‖ ≤ Bs := by
    have hK : IsCompact (Set.pi univ fun _ : ι × Fin n => Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hsc.continuousOn
    exact ⟨C, fun θ hθ => hC θ fun r _ => Ico_subset_Icc_self (hθ r (mem_univ r))⟩
  have hBm : MeasurableSet (unitaryAngleBox ι n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hΦint := integrableOn_vandermonde_sq_mul_torusStableOrbital hexist μG hc hf
  -- the limit on the box
  have hbox : Tendsto (fun j => ∫ θ in unitaryAngleBox ι n,
      torusWeylIntegrand μG c f (fun z => coeffCharacterConj mu z * (ρ j z : ℂ)) θ) atTop
      (𝓝 (∫ θ in unitaryAngleBox ι n, ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ *
        starRingEnd ℂ (torusSchurValue ι n mu θ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun θ => ‖((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ‖ * Bs)
      (fun j => (hEWF j).1.aestronglyMeasurable) (hΦint.norm.mul_const Bs)
      (fun j => ?_) (Eventually.of_forall fun θ => ?_)
    · refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun θ hθ => ?_)
      have h1 : ‖torusSchurValue ι n mu θ‖ ≤ Bs := hBs θ hθ
      have h2 := hρ0 j (charpolyCoeffs ι n p (torusPoint ι n p θ))
      have h3 := hρ1 j (charpolyCoeffs ι n p (torusPoint ι n p θ))
      have h4 : 0 ≤ ‖((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ‖ := norm_nonneg _
      rw [hW]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2,
        Complex.norm_conj] at h4 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h1 h4,
        mul_le_of_le_one_left (mul_nonneg h4 (norm_nonneg (torusSchurValue ι n mu θ))) h3]
    · have h1 := tendsto_cutoff_mul_vandermonde_sq (p := p) hρlim θ
        (torusStableOrbital p μG c f θ * starRingEnd ℂ (torusSchurValue ι n mu θ))
      rw [mul_assoc]
      exact h1.congr fun j => (hW j θ).symm
  -- the limit on the group
  have hreg : ∀ᵐ g ∂μG, IsRegularPoint ι n p g := by
    rw [ae_iff]
    exact measure_setOf_not_isRegularPoint μG
  have hfχ : Integrable (fun g => f g * coeffCharacterConj mu (charpolyCoeffs ι n p g)) μG :=
    (hfc.mul (hχcc.comp continuous_charpolyCoeffs)).integrable_of_hasCompactSupport
      (hf.1.mul_right (f' := fun g => coeffCharacterConj mu (charpolyCoeffs ι n p g)))
  have hgrp : Tendsto (fun j => ∫ g in {g : G | IsEllipticPoint ι n p g},
      f g * (coeffCharacterConj mu (charpolyCoeffs ι n p g) * (ρ j (charpolyCoeffs ι n p g) : ℂ))
        ∂μG) atTop
      (𝓝 (∫ g in {g : G | IsEllipticPoint ι n p g},
        f g * coeffCharacterConj mu (charpolyCoeffs ι n p g) ∂μG)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun g => ‖f g * coeffCharacterConj mu (charpolyCoeffs ι n p g)‖) (fun j => ?_)
      hfχ.norm.integrableOn (fun j => Eventually.of_forall fun g => ?_)
      (ae_restrict_of_ae (hreg.mono fun g hg => ?_))
    · exact (hfc.mul ((hΘc j).comp continuous_charpolyCoeffs)).aestronglyMeasurable
    · rw [← mul_assoc, norm_mul _ (ρ j _ : ℂ), Complex.norm_real, Real.norm_of_nonneg (hρ0 _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hρ1 _ _)
    · have hz : charpolyCoeffs ι n p g ∉ singularCoeffs ι n := by
        rw [charpolyCoeffs_mem_singularCoeffs_iff, not_not]
        exact hg
      have h1 := ((Complex.continuous_ofReal.tendsto _).comp (hρlim _ hz)).const_mul
        (f g * coeffCharacterConj mu (charpolyCoeffs ι n p g))
      simpa only [Function.comp_apply, Complex.ofReal_one, mul_one, mul_assoc] using h1
  have hA : ∫ g in {g : G | IsEllipticPoint ι n p g},
      f g * coeffCharacterConj mu (charpolyCoeffs ι n p g) ∂μG =
      ((c : ℂ) / (Fintype.card W : ℂ)) * ∫ θ in unitaryAngleBox ι n,
        ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ *
          starRingEnd ℂ (torusSchurValue ι n mu θ) :=
    tendsto_nhds_unique hgrp ((hbox.const_mul ((c : ℂ) / (Fintype.card W : ℂ))).congr
      fun j => ((hEWF j).2).symm)
  have hG : ∫ g, f g * starRingEnd ℂ (unitaryCharacter ι n p mu g) ∂μG =
      ∫ g in {g : G | IsEllipticPoint ι n p g},
        f g * coeffCharacterConj mu (charpolyCoeffs ι n p g) ∂μG := by
    simp only [star_unitaryCharacter_eq]
    exact integral_eq_setIntegral_elliptic μG hfc hf.1 hv (contDiff_coeffCharacterConj mu)
  rw [hG, hA, ← mul_assoc]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hW0 : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end Langlands.RealReductive

end
