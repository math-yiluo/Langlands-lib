import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedPresentation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Laurent coordinates on the active parameter line -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily
open scoped LaurentPolynomial Polynomial

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The value of a one-coordinate unramified character at the uniformizer. -/
def sliceCharacterCoordinate (χ : ParameterCharacter T Unit) : ℂˣ :=
  letI := T.topology
  χ.val (fun _ => T.uniformizerUnit)

theorem sliceCharacter_apply (χ : ParameterCharacter T Unit) (x : Unit → F.Carrierˣ) :
    letI := T.topology
    χ.val x = T.unramifiedCharacter (sliceCharacterCoordinate T χ) (x ()) := by
  let := T.topology
  let const : F.Carrierˣ →* (Unit → F.Carrierˣ) :=
    { toFun := fun a _ => a
      map_one' := rfl
      map_mul' _ _ := rfl }
  let φ := χ.val.toMonoidHom.comp const
  have hφ : T.IsUnramifiedCharacter φ := by
    intro a ha
    exact χ.property (show const a ∈ commonNormKernel (parameterNorms T Unit) by
      rw [mem_commonNormKernel]
      intro i
      exact ha)
  have hx : const (x ()) = x := funext fun a => by cases a; rfl
  have h := DFunLike.congr_fun (T.eq_unramifiedCharacter φ hφ) (x ())
  change χ.val (const (x ())) = T.unramifiedCharacter (sliceCharacterCoordinate T χ) (x ()) at h
  rwa [hx] at h

theorem sliceCharacterCoordinate_injective :
    Function.Injective (sliceCharacterCoordinate T) := by
  let := T.topology
  intro χ η h
  apply Subtype.ext
  ext x
  rw [sliceCharacter_apply, sliceCharacter_apply, h]

@[simp]
theorem coe_sliceCharacterCoordinate_parameterPoint (z : Unit → ℂ) :
    (sliceCharacterCoordinate T (parameterPoint T z) : ℂ) =
      RankinSelberg.spectralPoint T.residueCardinality (z ()) := by
  have h := regularEval_sliceSpectralPower T 1 z
  rw [zpow_one] at h
  simpa only [sliceCharacterCoordinate, regularEval, sliceSpectralPower, zpow_one,
    unramifiedEvaluationRegular_apply] using h

private theorem sliceCoordinate_parameterPoint_log (w : ℂˣ) :
    let z := fun _ : Unit => -(Complex.log (w : ℂ) / (Real.log T.residueCardinality : ℂ))
    sliceCharacterCoordinate T (parameterPoint T z) = w := by
  let z := fun _ : Unit => -(Complex.log (w : ℂ) / (Real.log T.residueCardinality : ℂ))
  have hq : (1 : ℝ) < (T.residueCardinality : ℝ) := by
    exact_mod_cast T.residueCardinality_gt_one
  have hlog : (Real.log T.residueCardinality : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hq).ne'
  apply Units.ext
  rw [coe_sliceCharacterCoordinate_parameterPoint, RankinSelberg.spectralPoint_eq_spectralParameter
    _ T.residueCardinality_real_pos]
  change Complex.exp (-(z ()) * (Real.log T.residueCardinality : ℂ)) = _
  rw [show -(z ()) * (Real.log T.residueCardinality : ℂ) = Complex.log (w : ℂ) by
    dsimp only [z]
    rw [neg_neg, div_mul_cancel₀ _ hlog]]
  exact Complex.exp_log w.ne_zero

/-- Every actual character of the one-coordinate torus comes from a complex parameter. -/
theorem slice_parameterPoint_surjective : Function.Surjective (parameterPoint T (ι := Unit)) := by
  intro χ
  let w := sliceCharacterCoordinate T χ
  refine ⟨fun _ => -(Complex.log (w : ℂ) / (Real.log T.residueCardinality : ℂ)), ?_⟩
  exact sliceCharacterCoordinate_injective T (sliceCoordinate_parameterPoint_log T w)

/-- A unit-circle coordinate can be realized by a purely imaginary complex parameter. -/
theorem exists_sliceParameter_unitary (w : ℂˣ) (hw : ‖(w : ℂ)‖ = 1) :
    ∃ z : Unit → ℂ, (z ()).re = 0 ∧ sliceCharacterCoordinate T (parameterPoint T z) = w := by
  let z := fun _ : Unit => -(Complex.log (w : ℂ) / (Real.log T.residueCardinality : ℂ))
  refine ⟨z, ?_, sliceCoordinate_parameterPoint_log T w⟩
  change (-(Complex.log (w : ℂ) / (Real.log T.residueCardinality : ℂ))).re = 0
  rw [Complex.neg_re, Complex.div_ofReal_re, Complex.log_re, hw, Real.log_one, zero_div, neg_zero]

private def sliceUniformizerEvaluation :
    letI := T.topology
    (Unit → F.Carrierˣ) →* RegularFunction T Unit :=
  letI := T.topology
  { toFun := unramifiedEvaluationRegular (parameterNorms T Unit)
    map_one' := unramifiedEvaluationRegular_one _
    map_mul' := unramifiedEvaluationRegular_mul _ }

/-- The uniformizer evaluation is a unit of the regular algebra, with inverse given by
evaluation at the inverse uniformizer. -/
def sliceRegularCoordinate : (RegularFunction T Unit)ˣ :=
  Units.map (sliceUniformizerEvaluation T) (toUnits (fun _ => T.uniformizerUnit))

private theorem sliceRegularCoordinate_pow (k : ℤ) :
    (sliceRegularCoordinate T ^ k : (RegularFunction T Unit)ˣ).val = sliceSpectralPower T k := by
  let := T.topology
  rw [sliceRegularCoordinate, ← map_zpow]
  simp only [Units.coe_map, Units.val_zpow_eq_zpow_val]
  change unramifiedEvaluationRegular (parameterNorms T Unit)
    ((fun _ : Unit => T.uniformizerUnit) ^ k) = _
  rfl

/-- Substitution of the regular uniformizer coordinate into a Laurent polynomial. -/
def sliceLaurentEval : ℂ[T;T⁻¹] →ₐ[ℂ] RegularFunction T Unit where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap ℂ _) (sliceRegularCoordinate T)
  commutes' c := LaurentPolynomial.eval₂_C _ _ c

@[simp]
theorem sliceLaurentEval_T (k : ℤ) :
    sliceLaurentEval T (LaurentPolynomial.T k) = sliceSpectralPower T k := by
  change LaurentPolynomial.eval₂ (algebraMap ℂ _) (sliceRegularCoordinate T)
    (LaurentPolynomial.T k) = _
  rw [LaurentPolynomial.eval₂_T, sliceRegularCoordinate_pow]

theorem sliceLaurentEval_apply (r : ℂ[T;T⁻¹]) (χ : ParameterCharacter T Unit) :
    (sliceLaurentEval T r).val χ =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (sliceCharacterCoordinate T χ) r := by
  let := T.topology
  let E := UnramifiedOperatorFamily.regularEval χ
  change E (sliceLaurentEval T r) = _
  induction r using LaurentPolynomial.induction_on' with
  | add r s hr hs =>
      rw [map_add, map_add, map_add, hr, hs]
  | C_mul_T k c =>
      rw [map_mul, map_mul, sliceLaurentEval_T, LaurentPolynomial.eval₂_C_mul_T]
      change E ((sliceLaurentEval T) ((algebraMap ℂ ℂ[T;T⁻¹]) c)) *
        E (sliceSpectralPower T k) = _
      rw [AlgHom.commutes, AlgHom.commutes]
      change c * (χ.val (fun _ => T.uniformizerUnit ^ k) : ℂ) =
        c * ((χ.val (fun _ => T.uniformizerUnit) ^ k : ℂˣ) : ℂ)
      rw [show (fun _ : Unit => T.uniformizerUnit ^ k) = (fun _ : Unit => T.uniformizerUnit) ^ k
        from rfl, map_zpow]

/-- Every regular function on the slice is given by a Laurent polynomial in the
uniformizer coordinate. -/
theorem sliceLaurentEval_surjective : Function.Surjective (sliceLaurentEval T) := by
  let := T.topology
  intro b
  obtain ⟨b, hb⟩ := b
  change b ∈ Algebra.adjoin ℂ (Set.range (unramifiedEvaluation (parameterNorms T Unit))) at hb
  induction hb using Algebra.adjoin_induction with
  | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      refine ⟨LaurentPolynomial.T (T.ord ((x ()) : F.Carrier)), Subtype.ext (funext fun χ => ?_)⟩
      rw [sliceLaurentEval_apply, LaurentPolynomial.eval₂_T]
      change _ = (χ.val x : ℂ)
      rw [sliceCharacter_apply, T.unramifiedCharacter_apply]
  | algebraMap c =>
      exact ⟨LaurentPolynomial.C c, (sliceLaurentEval T).commutes c⟩
  | add b c hb hc hb' hc' =>
      obtain ⟨f, hf⟩ := hb'
      obtain ⟨g, hg⟩ := hc'
      exact ⟨f + g, by rw [map_add, hf, hg]; rfl⟩
  | mul b c hb hc hb' hc' =>
      obtain ⟨f, hf⟩ := hb'
      obtain ⟨g, hg⟩ := hc'
      exact ⟨f * g, by rw [map_mul, hf, hg]; rfl⟩

/-- Ordinary polynomials are evaluated by substituting the uniformizer coordinate. -/
theorem sliceLaurentEval_toLaurent (r : ℂ[X]) (χ : ParameterCharacter T Unit) :
    (sliceLaurentEval T r.toLaurent).val χ = r.eval (sliceCharacterCoordinate T χ : ℂ) := by
  rw [sliceLaurentEval_apply, LaurentPolynomial.eval₂_toLaurent]
  rfl

/-- Multiplication by a sufficiently large coordinate power clears the negative
exponents of a regular scalar. -/
theorem exists_slicePolynomial (b : RegularFunction T Unit) :
    ∃ (n : ℕ) (r : ℂ[X]), ∀ χ : ParameterCharacter T Unit,
        r.eval (sliceCharacterCoordinate T χ : ℂ) =
          b.val χ * (sliceCharacterCoordinate T χ : ℂ) ^ n := by
  obtain ⟨f, rfl⟩ := sliceLaurentEval_surjective T b
  obtain ⟨n, r, hr⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨n, r, fun χ => ?_⟩
  rw [← sliceLaurentEval_toLaurent T r, hr, map_mul]
  let := T.topology
  change (sliceLaurentEval T f).val χ *
    (sliceLaurentEval T (LaurentPolynomial.T (n : ℤ))).val χ = _
  rw [sliceLaurentEval_apply T (LaurentPolynomial.T (n : ℤ)) χ, LaurentPolynomial.eval₂_T_n]

end Langlands.NormalizedIntertwining
