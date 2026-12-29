import Langlands.Endoscopy.Classification.BinaryLevel
import Langlands.BaseChange.InducedRotationCosetTrace
import Langlands.AllField.Group.GL.BlockModulusHaarProof

/-! # The normalized constant term of the binary test -/

noncomputable section
namespace Langlands.Endoscopy.Classification.BinaryGL
open MeasureTheory GeneralLinear GeneralLinear.BlockShape HarmonicAnalysis BaseChange
open scoped Classical NNReal ENNReal
universe u

local notation "B" => BlockShape.singletons 2
variable {E : Type u} [Field E]

/-- Coordinates on the diagonal Levi, in the order of the two inducing characters. -/
def diagLevi (a b : Eˣ) : (B).Levi E := singletonLevi E ![a, b]

theorem det_scalar_one (a : Eˣ) : determinant (scalar (n := 1) a) = a := by
  change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) a) = a
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]

theorem scalar_det_one (x : GeneralLinear 1 E) : scalar (determinant x) = x := by
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  change (Matrix.scalar (Fin 1) x.val.det) 0 0 = _
  simp

theorem diagLevi_surjective (m : (B).Levi E) : ∃ a b, m = diagLevi a b := by
  refine ⟨determinant (m 0), determinant (m 1), ?_⟩
  funext i
  change Fin 2 at i
  fin_cases i <;> exact (scalar_det_one _).symm

theorem diagLevi_embedding (a b : Eˣ) : (B).leviEmbedding E (diagLevi a b) = upper a b 0 := by
  apply Units.ext
  rw [diagLevi, leviEmbedding_singletonLevi_val, upper_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem radical_upper (u : (B).unipotentRadical E) : ∃ w, u.val.val = upper 1 1 w := by
  have hu := (singletons_mem_unipotentRadical_iff E _).mp u.property
  change (∀ i j : Fin 2, j < i → u.val.val.val i j = 0) ∧
    ∀ i : Fin 2, u.val.val.val i i = 1 at hu
  refine ⟨u.val.val.val 0 1, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hu.2, hu.1 1 0 (by decide)]

theorem diag_mul_radical (a b : Eˣ) (w : E) :
    (B).leviEmbedding E (diagLevi a b) * upper 1 1 w = upper a b (a.val * w) := by
  rw [diagLevi_embedding]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem radical_mul_diag (a b : Eˣ) (w : E) :
    upper 1 1 w * (B).leviEmbedding E (diagLevi a b) = upper a b (w * b.val) := by
  rw [diagLevi_embedding]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem diagLevi_modulus (T : LocalFieldData E) (a b : Eˣ) :
    T.leviModulus B (diagLevi a b) = T.normalizedAbsUnits (a / b) := by
  rw [T.leviModulus_apply, map_div]
  change (∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    T.determinantNorm 1 (scalar (![a,b] i)) ^ 1 /
      T.determinantNorm 1 (scalar (![a,b] j)) ^ 1) = _
  have h₀ : Finset.univ.filter (fun j : Fin 2 => 0 < j) = {1} := by decide
  have h₁ : Finset.univ.filter (fun j : Fin 2 => 1 < j) = ∅ := by decide
  rw [Fin.prod_univ_two, h₀, h₁]
  simp

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
local notation "ν" => ValuativeRel.valuation E
local notation "T₀" => LocalFieldData.ofInstances E
local notation "R₀" => (radicalCompact E B : Set (BlockShape.unipotentRadical B E))

theorem mem_radicalCompact {u : (B).unipotentRadical E} {w : E}
    (hw : u.val.val = upper 1 1 w) : u ∈ R₀ ↔ ν w ≤ 1 := by
  change u.val.val ∈ standardMaximalCompact E 2 ↔ _
  rw [hw]
  constructor
  · intro h
    have h' := (GeneralLinearGroup.mem_integralSubgroup _ _ _).1 h
    exact h'.1 0 1
  · exact upper_one_integral 1 w (by simp)

variable [MeasurableSpace (GeneralLinear 2 E)] [BorelSpace (GeneralLinear 2 E)]
local notation "du" => standardRadicalHaar E B

theorem measurable_radicalCompact : MeasurableSet R₀ := by
  exact ((isOpen_standardMaximalCompact E 2).preimage
    (continuous_subtype_val.comp continuous_subtype_val)).measurableSet

theorem radical_integral (z : ℂ) :
    (∫ u, (R₀).indicator (fun _ => z) u ∂du) = z := by
  rw [integral_indicator_const _ measurable_radicalCompact, measureReal_def,
    coe_radicalCompact, standardRadicalHaar_radicalCompact, ENNReal.toReal_one, one_smul]

theorem radical_integral_conj (m : (B).Levi E) (z : ℂ) :
    (∫ u, (R₀).indicator (fun _ => z) ((B).leviAction E m u) ∂du) =
      (((((T₀).leviModulus B m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : ℂ) * z := by
  have ha : Measurable ((B).leviAction E m) :=
    (((B).continuous_leviAction E).comp (continuous_const.prodMk continuous_id)).measurable
  have hscale : (du).map ((B).leviAction E m) = (((T₀).leviModulus B m : ℝ≥0)⁻¹) • du :=
    @Langlands.AllField.glBlockModulusHaar E _ T₀ 2 B
      inferInstance (inferInstance : BorelSpace ((B).unipotentRadical E))
      du (isHaarMeasure_standardRadicalHaar E B) m
  rw [← integral_map ha.aemeasurable
    (stronglyMeasurable_const.indicator measurable_radicalCompact).aestronglyMeasurable,
    hscale, integral_smul_nnreal_measure, radical_integral]
  exact Complex.real_smul

section
omit [MeasurableSpace (GeneralLinear 2 E)] [BorelSpace (GeneralLinear 2 E)]

theorem half_mul_inv_modulus (m : (B).Levi E) :
    ((T₀).leviHalfModulus B m : ℂ) *
      ((((T₀).leviModulus B m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      ((NNReal.sqrt ((T₀).leviModulus B m : ℝ≥0)⁻¹ : ℝ) : ℂ) := by
  rw [LocalFieldData.leviHalfModulus_apply, ← Complex.ofReal_mul, ← NNReal.coe_mul]
  have h (x : ℝ≥0) (hx : x ≠ 0) : NNReal.sqrt x * x⁻¹ = NNReal.sqrt x⁻¹ := by
    have hn : NNReal.sqrt x ≠ 0 := by simpa using hx
    rw [NNReal.sqrt_inv, ← NNReal.mul_self_sqrt x, NNReal.sqrt_mul_self, mul_inv_rev,
      mul_inv_cancel_left₀ hn]
  rw [h _ (Units.ne_zero _)]

theorem half_right {P : Set Eˣ} {t a b : Eˣ} (hp : SmallShell P t) (hs : b / a ∈ P) :
    ((T₀).leviHalfModulus B (diagLevi a b) : ℂ) = (factor t : ℂ) := by
  rw [LocalFieldData.leviHalfModulus_apply, diagLevi_modulus, Real.coe_sqrt,
    LocalFieldData.normalizedAbsUnits_coe, ← hp.factor_eq (s := b / a) (.inl hs),
    factor_small (hp.lt _ hs), inv_div]

theorem half_left {P : Set Eˣ} {t a b : Eˣ} (hp : SmallShell P t) (hs : a / b ∈ P) :
    ((T₀).leviHalfModulus B (diagLevi a b) : ℂ) *
      ((((T₀).leviModulus B (diagLevi a b) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (factor t : ℂ) := by
  rw [half_mul_inv_modulus, diagLevi_modulus, ← Units.val_inv_eq_inv_val, ← map_inv,
    Real.coe_sqrt, LocalFieldData.normalizedAbsUnits_coe,
    ← hp.factor_eq (s := a / b) (.inl hs), factor_small (hp.lt _ hs)]

end

/-- Ordinary compact conjugation invariance eliminates the compact average. -/
theorem constantTerm_integral (f : SchwartzBruhat (GeneralLinear 2 E))
    (hk : ∀ k ∈ standardMaximalCompact E 2, ∀ g, f (k⁻¹ * g * k) = f g) (m : (B).Levi E) :
    normalizedParabolicConstantTerm E B f m = ((T₀).leviHalfModulus B m : ℂ) *
      ∫ u : (B).unipotentRadical E, f ((B).leviEmbedding E m * u.val.val) ∂du := by
  rw [normalizedParabolicConstantTerm_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have h (k : standardMaximalCompact E 2) := hk _ k.property ((B).leviEmbedding E m * u.val.val)
  simp only [mul_assoc _ ((B).leviEmbedding E m) u.val.val, h,
    integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 800000 in
/-- The two diagonal regions carry the same coefficient. The first acquires the
inverse modulus from the radical, while on the second the radical has volume one. -/
theorem constantTerm_eq {P : Set Eˣ} {t : Eˣ} (hp : SmallShell P t) {z : ℂ}
    {f : SchwartzBruhat (GeneralLinear 2 E)} (hf : TriangularValues P z f)
    (hk : ∀ k ∈ standardMaximalCompact E 2, ∀ g, f (k⁻¹ * g * k) = f g) (a b : Eˣ) :
    normalizedParabolicConstantTerm E B f (diagLevi a b) = (factor t : ℂ) * z *
      ((if ν b.val = 1 ∧ a / b ∈ P then 1 else 0) +
       (if ν a.val = 1 ∧ b / a ∈ P then 1 else 0)) := by
  rw [constantTerm_integral f hk]
  by_cases hl : ν b.val = 1 ∧ a / b ∈ P
  · have hr : ¬ (ν a.val = 1 ∧ b / a ∈ P) := by
      intro h
      exact small_disjoint hp.lt hl.2 (by rw [inv_div]; exact h.2)
    have he (u : (B).unipotentRadical E) :
        f ((B).leviEmbedding E (diagLevi a b) * u.val.val) =
          (R₀).indicator (fun _ => z) ((B).leviAction E (diagLevi a b) u) := by
      let v := (B).leviAction E (diagLevi a b) u
      have hv : (B).leviEmbedding E (diagLevi a b) * u.val.val =
          v.val.val * (B).leviEmbedding E (diagLevi a b) := by
        exact (inv_mul_cancel_right ((B).leviEmbedding E (diagLevi a b) * u.val.val)
          ((B).leviEmbedding E (diagLevi a b))).symm
      obtain ⟨w, hw⟩ := radical_upper v
      rw [hv, hw, radical_mul_diag, hf, Set.indicator_apply, mem_radicalCompact hw]
      simp only [map_mul, hl.1, mul_one, hl.2, and_self, true_or, and_true]
    simp only [he, radical_integral_conj, ← mul_assoc, half_left hp hl.2, ite_eq_left hl,
      ite_eq_right hr, add_zero, mul_one]
  by_cases hr : ν a.val = 1 ∧ b / a ∈ P
  · have he (u : (B).unipotentRadical E) :
        f ((B).leviEmbedding E (diagLevi a b) * u.val.val) = (R₀).indicator (fun _ => z) u := by
      obtain ⟨w, hw⟩ := radical_upper u
      rw [hw, diag_mul_radical, hf, Set.indicator_apply, mem_radicalCompact hw]
      simp only [map_mul, hr.1, one_mul, hr.2, and_self, or_true, and_true]
    simp only [he, radical_integral, half_right hp hr.2, ite_eq_right hl, ite_eq_left hr, zero_add, mul_one]
  · have he (u : (B).unipotentRadical E) :
        f ((B).leviEmbedding E (diagLevi a b) * u.val.val) = 0 := by
      obtain ⟨w, hw⟩ := radical_upper u
      rw [hw, diag_mul_radical, hf, ite_eq_right (fun h => h.2.elim hl hr)]
    simp only [he, integral_zero, ite_eq_right hl, ite_eq_right hr, zero_add, mul_zero]

end Langlands.Endoscopy.Classification.BinaryGL
