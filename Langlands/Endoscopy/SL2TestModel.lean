import Langlands.Endoscopy.SL2Model
import Langlands.Group.GL.LocalFieldTopology
import Langlands.LocalField.NonzeroParameter
import Langlands.Representation.Induction.CompactLocallyConstant
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.LocallyProfiniteProof

/-! # The open-cell test in the normalized principal series of SL₂ -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.GroupScheme.SpecialLinear
open Langlands.GroupScheme.SplitExistence Filter
open scoped NNReal Topology

namespace Langlands.Endoscopy.SL2

universe u

variable {F : Type u} [Field F]

private theorem upper_first_factor (p : B F) :
    sl2Diag (first F p) * sl2Upper ((↑(first F p)⁻¹ : F) * p.val 0 1) = p.val := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, Fin.sum_univ_two, -first_val, ← mul_assoc]
  · rfl
  · exact p.property.symm
  · rw [← Units.val_inv_eq_inv_val]
    rfl

private theorem chart_inv_matrix (b : F) :
    ((chart b)⁻¹ : G F).val = !![b, 1; -1, 0] := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [chart_matrix]
  rfl

private theorem chart_factor (g : G F) (c : Fˣ) (hc : g 1 0 = (c : F)) :
    ∃ p : B F, first F p = c⁻¹ ∧ g = p.val * chart ((↑c⁻¹ : F) * g 1 1) := by
  let b := (↑c⁻¹ : F) * g 1 1
  have hp : (g * (chart b)⁻¹) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, chart_inv_matrix, Matrix.mul_apply]
    simp [Fin.sum_univ_two, hc, b]
  let p : B F := ⟨g * (chart b)⁻¹, hp⟩
  refine ⟨p, ?_, (inv_mul_cancel_right g (chart b)).symm⟩
  apply inv_injective
  rw [inv_inv]
  apply Units.ext
  change (g * (chart b)⁻¹) 1 1 = (c : F)
  rw [Matrix.SpecialLinearGroup.coe_mul, chart_inv_matrix, Matrix.mul_apply]
  simp [Fin.sum_univ_two, hc]

variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  (χ : Quasicharacter F) (s : ℂ)

private def weight : Fˣ →* ℂˣ :=
  χ.toMonoidHom * Shahidi.complexPower (Plancherel.fieldNormUnits F) (s + 1)

private theorem weight_apply (a : Fˣ) :
    (weight χ s a : ℂ) = (χ a : ℂ) * TateRecovery.absPower a (s + 1) := by
  let r : ℝ≥0 := Plancherel.fieldNormUnits F a
  have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Plancherel.fieldNormUnits F a).ne_zero
  change (χ a : ℂ) * ((r : ℝ) : ℂ) ^ (s + 1) =
    (χ a : ℂ) * Complex.exp ((s + 1) * (Real.log (r : ℝ) : ℂ))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr),
    Complex.ofReal_log r.coe_nonneg, mul_comm (s + 1)]

private theorem twist_apply (p : B F) (z : ℂ) :
    twist (halfModulus F).toMonoidHom (inducing χ s) p z =
      (weight χ s (first F p) : ℂ) * z := by
  let δ := Plancherel.fieldNormUnits F
  let a := first F p
  change (Jacquet.complexCharacter δ a : ℂ) *
    (((χ.toMonoidHom a : ℂ) * (Shahidi.complexPower δ s a : ℂ)) * z) = _
  unfold weight
  rw [Shahidi.complexPower_add]
  simp only [MonoidHom.mul_apply, Units.val_mul, Jacquet.complexCharacter_apply,
    Shahidi.complexPower_apply, Complex.cpow_one, δ, a]
  ring

private theorem section_iff (f : G F → ℂ) :
    IsSection χ s f ↔
    (∀ (p : B F) (g : G F), f (p.val * g) = (weight χ s (first F p) : ℂ) * f g) ∧
    ∃ K : OpenSubgroup (G F), ∀ (k : K) (g : G F), f (g * k.val) = f g := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨K, hK⟩ := v.property
    refine ⟨fun p g => ?_, K, fun k g => ?_⟩
    · rw [← twist_apply]
      exact v.val.property p g
    · exact congrArg (fun w => (w : Induction.EquivariantFunctions (B F)
        (twist (halfModulus F).toMonoidHom (inducing χ s))).val g) (hK k)
  · rintro ⟨hc, K, hK⟩
    refine ⟨Induction.smoothFunctionOf (B F) (twist (halfModulus F).toMonoidHom (inducing χ s))
      f ?_ K hK, rfl⟩
    intro p g
    rw [twist_apply, hc]

/-- Normalized covariance in the diagonal and unipotent coordinates. -/
theorem isSection_iff (f : G F → ℂ) :
    IsSection χ s f ↔
    (∀ (a : Fˣ) (b : F) (g : G F), f (sl2Diag a * sl2Upper b * g) =
      (χ a : ℂ) * TateRecovery.absPower a (s + 1) * f g) ∧
    ∃ K : OpenSubgroup (G F), ∀ (k : K) (g : G F), f (g * k.val) = f g := by
  rw [section_iff]
  refine and_congr_left' ⟨fun h a b g => ?_, fun h p g => ?_⟩
  · have ht := h (upper a b) g
    rw [first_upper, weight_apply] at ht
    exact ht
  · rw [weight_apply, ← upper_first_factor p, h]

variable (φ : SchwartzBruhat F)

private theorem test_open (g : G F) (c : Fˣ) (hc : g 1 0 = (c : F)) :
    test χ s φ g = (weight χ s c⁻¹ : ℂ) * φ ((↑c⁻¹ : F) * g 1 1) := by
  have h : g 1 0 ≠ 0 := hc ▸ c.ne_zero
  have hu : Units.mk0 (g 1 0) h = c := Units.ext hc
  rw [test, dite_eq_right h, weight_apply]
  simp only [hu]

private theorem test_coset (p : B F) (b : F) :
    test χ s φ (p.val * chart b) = (weight χ s (first F p) : ℂ) * φ b := by
  have hc : (p.val * chart b) 1 0 = (↑(first F p)⁻¹ : F) := by
    rw [upper_mul_bottomRow _ _ p.property, chart_matrix]
    simp only [show (!![(0 : F), -1; 1, b]) 1 0 = 1 from rfl, mul_one]
    rfl
  rw [test_open χ s φ _ _ hc, inv_inv, upper_mul_bottomRow _ _ p.property, chart_matrix]
  change _ * φ ((first F p : F) * ((↑(first F p)⁻¹ : F) * b)) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Restriction to the pinned chart recovers the original test. -/
theorem test_chart (b : F) : test χ s φ (chart b) = φ b := by
  simpa using test_coset χ s φ 1 b

private theorem test_covariant (p : B F) (g : G F) :
    test χ s φ (p.val * g) = (weight χ s (first F p) : ℂ) * test χ s φ g := by
  by_cases h : g 1 0 = 0
  · have hp : (p.val * g) 1 0 = 0 := by rw [upper_mul_bottomRow _ _ p.property, h, mul_zero]
    simp [test, h, hp]
  · obtain ⟨q, _, hq⟩ := chart_factor g (Units.mk0 (g 1 0) h) rfl
    rw [hq, ← mul_assoc, ← Subgroup.coe_mul, test_coset, test_coset,
      map_mul, map_mul, Units.val_mul, mul_assoc]

private theorem weight_locallyConstant : IsLocallyConstant (fun a => (weight χ s a : ℂ)) := by
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  have hχ := RankinSelberg.isLocallyConstant_of_continuous_complex_character
    χ.toMonoidHom χ.continuous
  exact hχ.mul ((Plancherel.fieldNormUnits_isLocallyConstant F).comp
    (fun r : ℝ≥0ˣ => (((r : ℝ≥0) : ℝ) : ℂ) ^ (s + 1)))

private theorem weight_near_one :
    ∀ᶠ x : F in 𝓝 1, ∃ c : Fˣ, x = (c : F) ∧ (weight χ s c⁻¹ : ℂ) = 1 := by
  rw [← Units.val_one (α := F), ← IsOpenUnits.isOpenEmbedding_unitsVal.map_nhds_eq,
    eventually_map]
  filter_upwards [(weight_locallyConstant χ s).eventually_eq (1 : Fˣ)] with c hc
  have hw : weight χ s c = 1 := Units.ext (by simpa using hc)
  exact ⟨c, rfl, by rw [map_inv, hw, inv_one, Units.val_one]⟩

private theorem test_near_chart (b : F) :
    ∀ᶠ g in 𝓝 (chart b), test χ s φ g = φ b := by
  have h₀ : Tendsto (fun g : G F => g 1 0) (𝓝 (chart b)) (𝓝 1) := by
    have h : Continuous (fun g : G F => g 1 0) := by fun_prop
    simpa [chart_matrix] using h.tendsto (chart b)
  have h₁ : Tendsto (fun g : G F => g 1 1) (𝓝 (chart b)) (𝓝 b) := by
    have h : Continuous (fun g : G F => g 1 1) := by fun_prop
    simpa [chart_matrix] using h.tendsto (chart b)
  have hr : Tendsto (fun g : G F => (g 1 0)⁻¹ * g 1 1) (𝓝 (chart b)) (𝓝 b) := by
    simpa only [inv_one, one_mul] using (h₀.inv₀ one_ne_zero).mul h₁
  filter_upwards [h₀.eventually (weight_near_one χ s),
    hr.eventually ((SchwartzBruhat.locallyConstant φ).eventually_eq b)] with g hg hg'
  obtain ⟨c, hc, hw⟩ := hg
  rw [test_open χ s φ g c hc, hw, one_mul, Units.val_inv_eq_inv_val, ← hc]
  exact hg'

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem continuous_chart : Continuous (chart (F := F)) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun a : F => (chart a).val i j)
  simp_rw [chart_matrix]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem uniform_on_support :
    ∀ᶠ k in 𝓝 (1 : G F), ∀ b ∈ tsupport (φ : F → ℂ), test χ s φ (chart b * k) = φ b := by
  apply (SchwartzBruhat.hasCompactSupport φ).isCompact.eventually_forall_of_forall_eventually
  intro b _
  have hcont : Continuous (fun z : G F × F => chart z.2 * z.1) :=
    (continuous_chart.comp continuous_snd).mul continuous_fst
  have ht := hcont.tendsto ((1 : G F), b)
  dsimp only at ht
  rw [mul_one] at ht
  have ht' := ht.eventually (test_near_chart χ s φ b)
  have hφ := (continuous_snd.tendsto ((1 : G F), b)).eventually
    ((SchwartzBruhat.locallyConstant φ).eventually_eq b)
  exact (ht'.and hφ).mono fun z hz => hz.1.trans hz.2.symm

private theorem nonzero_factor (g : G F) (hg : test χ s φ g ≠ 0) :
    ∃ (p : B F) (b : F), g = p.val * chart b ∧ b ∈ tsupport (φ : F → ℂ) := by
  have hc : g 1 0 ≠ 0 := by
    intro h
    exact hg (by simp [test, h])
  obtain ⟨p, _, hp⟩ := chart_factor g (Units.mk0 _ hc) rfl
  refine ⟨p, _, hp, subset_tsupport _ ?_⟩
  rw [hp, test_coset] at hg
  exact right_ne_zero_of_mul hg

private theorem test_stabilizer_open :
    IsOpen (Induction.rightFunctionStabilizer (test χ s φ) : Set (G F)) := by
  have hfix : ∀ᶠ k in 𝓝 (1 : G F), ∀ g : G F, test χ s φ g ≠ 0 →
      test χ s φ (g * k) = test χ s φ g := by
    refine (uniform_on_support χ s φ).mono ?_
    intro k hk g hg
    obtain ⟨p, b, rfl, hb⟩ := nonzero_factor χ s φ g hg
    rw [mul_assoc, test_covariant, hk b hb, test_coset]
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  apply mem_of_superset (inter_mem hfix (inv_mem_nhds_one (G F) hfix))
  intro k hk g
  by_cases h : test χ s φ g = 0
  · by_cases h' : test χ s φ (g * k) = 0
    · exact h'.trans h.symm
    · have hback := hk.2 (g * k) h'
      rw [mul_inv_cancel_right] at hback
      exact hback.symm
  · exact hk.1 g h

/-- The extension by zero belongs to the normalized smooth induction. -/
theorem test_isSection : IsSection χ s (test χ s φ) := by
  refine (section_iff χ s _).mpr ⟨test_covariant χ s φ, ?_⟩
  exact ⟨⟨_, test_stabilizer_open χ s φ⟩, fun k g => k.property g⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem continuous_lower : Continuous (sl2Lower (R := F)) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun a : F => (sl2Lower a).val i j)
  fin_cases i <;> fin_cases j <;> simp [sl2Lower] <;> fun_prop

private theorem exists_open_translate (K : OpenSubgroup (G F)) (g : G F) :
    ∃ k : K, (g * k.val) 1 0 ≠ 0 := by
  by_cases h : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := (BinaryUpper.diagonalUnit (⟨g, h⟩ : B F)).ne_zero
    have h₀ : sl2Lower (0 : F) = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [sl2Lower]
    have hv : sl2Lower ⁻¹' (K : Set (G F)) ∈ 𝓝 (0 : F) :=
      (K.isOpen.preimage continuous_lower).mem_nhds (by simp [h₀])
    obtain ⟨t, ht, htK⟩ := LocalField.exists_nonzero_mem_of_mem_nhds_zero F hv
    refine ⟨⟨sl2Lower t, htK⟩, ?_⟩
    change (g * sl2Lower t) 1 0 ≠ 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    simpa [sl2Lower, Fin.sum_univ_two, h] using mul_ne_zero hd ht
  · exact ⟨1, by simpa using h⟩

/-- A smooth section is determined by its restriction to the chart. -/
theorem section_ext {f f' : G F → ℂ} (hf : IsSection χ s f) (hf' : IsSection χ s f')
    (heq : ∀ b, f (chart b) = f' (chart b)) : f = f' := by
  obtain ⟨hc, K, hk⟩ := (section_iff χ s f).mp hf
  obtain ⟨hc', L, hl⟩ := (section_iff χ s f').mp hf'
  funext g
  obtain ⟨k, h⟩ := exists_open_translate (K ⊓ L) g
  obtain ⟨p, _, hp⟩ := chart_factor (g * k.val) (Units.mk0 _ h) rfl
  calc
    f g = f (g * k.val) := (hk ⟨k.val, k.property.1⟩ g).symm
    _ = f' (g * k.val) := by rw [hp, hc, hc', heq]
    _ = f' g := hl ⟨k.val, k.property.2⟩ g

/-- The normalized smooth model and its unique extension of each Schwartz–Bruhat test. -/
theorem testModel (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (χ : Quasicharacter F) (s : ℂ) : TestModelStatement F χ s := by
  refine ⟨isSection_iff χ s, fun φ => ⟨test_isSection χ s φ, test_chart χ s φ, ?_⟩⟩
  intro f hf h
  exact section_ext χ s hf (test_isSection χ s φ) fun b => (h b).trans (test_chart χ s φ b).symm

end Langlands.Endoscopy.SL2
