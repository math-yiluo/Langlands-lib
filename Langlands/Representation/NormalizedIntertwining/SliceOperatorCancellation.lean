import Langlands.Representation.NormalizedIntertwining.SliceCharacterTopology
import Langlands.Representation.Plancherel.PolynomialOperatorFactorDivision
import Langlands.Representation.Plancherel.UnitCirclePolynomialCancellation

/-! # Cancellation of polynomial operator numerators on the active slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily
open scoped LaurentPolynomial Polynomial

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The point of the active parameter torus whose uniformizer value is the given
unit-circle element. -/
def sliceUnitaryPoint (z : Circle) : ParameterCharacter T Unit :=
  (sliceCharacterHomeomorph T).symm (Circle.toUnits z)

@[simp]
theorem sliceCharacterCoordinate_sliceUnitaryPoint (z : Circle) :
    sliceCharacterCoordinate T (sliceUnitaryPoint T z) = Circle.toUnits z :=
  sliceCharacterCoordinate_homeomorph_symm T _

theorem exists_parameterPoint_eq_sliceUnitaryPoint (z : Circle) :
    ∃ s : Unit → ℂ, (s ()).re = 0 ∧ parameterPoint T s = sliceUnitaryPoint T z := by
  obtain ⟨s, hs, hcoord⟩ := exists_sliceParameter_unitary T (Circle.toUnits z) z.norm_coe
  exact ⟨s, hs, sliceCharacterCoordinate_injective T
    (hcoord.trans (sliceCharacterCoordinate_sliceUnitaryPoint T z).symm)⟩

private def shiftedSlicePolynomial (n : ℕ) (r : ℂ[X]) : RegularFunction T Unit :=
  sliceLaurentEval T (r.toLaurent * LaurentPolynomial.T (-(n : ℤ)))

private theorem shiftedSlicePolynomial_val (n : ℕ) (r : ℂ[X]) (χ : ParameterCharacter T Unit) :
    (shiftedSlicePolynomial T n r).val χ =
      r.eval (sliceCharacterCoordinate T χ : ℂ) * (sliceCharacterCoordinate T χ : ℂ) ^ (-(n : ℤ)) := by
  let := T.topology
  rw [shiftedSlicePolynomial, map_mul]
  change (sliceLaurentEval T r.toLaurent).val χ *
    (sliceLaurentEval T (LaurentPolynomial.T (-(n : ℤ)))).val χ = _
  rw [sliceLaurentEval_toLaurent, sliceLaurentEval_apply T (LaurentPolynomial.T _) χ,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

private theorem undo_slicePolynomial_shift (b : RegularFunction T Unit) (n : ℕ) (r : ℂ[X])
    (χ : ParameterCharacter T Unit)
    (h : r.eval (sliceCharacterCoordinate T χ : ℂ) =
      b.val χ * (sliceCharacterCoordinate T χ : ℂ) ^ n) :
    r.eval (sliceCharacterCoordinate T χ : ℂ) *
      (sliceCharacterCoordinate T χ : ℂ) ^ (-(n : ℤ)) = b.val χ := by
  rw [h, mul_assoc, ← zpow_natCast (sliceCharacterCoordinate T χ : ℂ),
    ← zpow_add₀ (sliceCharacterCoordinate T χ).ne_zero, add_neg_cancel, zpow_zero, mul_one]

private theorem norm_slicePolynomial_on_circle (b : RegularFunction T Unit) (n : ℕ) (r : ℂ[X])
    (h : ∀ χ : ParameterCharacter T Unit,
      r.eval (sliceCharacterCoordinate T χ : ℂ) = b.val χ * (sliceCharacterCoordinate T χ : ℂ) ^ n)
    (z : Circle) :
    ‖r.eval (z : ℂ)‖ = ‖b.val (sliceUnitaryPoint T z)‖ := by
  have hz : (sliceCharacterCoordinate T (sliceUnitaryPoint T z) : ℂ) = (z : ℂ) := by
    rw [sliceCharacterCoordinate_sliceUnitaryPoint]
    rfl
  simpa only [hz, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one] using
    congrArg norm (h (sliceUnitaryPoint T z))

variable {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A bound for each scalar linear test on a dense subset of the unit circle
allows a single scalar factor to be removed from both the denominator and the
polynomial operator numerator. The remaining denominator has no unit-circle
zeros. -/
theorem exists_sliceOperatorQuotient (b : RegularFunction T Unit)
    (hb : ∃ χ : ParameterCharacter T Unit, b.val χ ≠ 0)
    (A : ParameterCharacter T Unit → V →ₗ[ℂ] W)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit)) (fun χ => A χ.val))
    (D : Set Circle) (hD : Dense D)
    (hbound : ∀ (v : V) (ℓ : W →ₗ[ℂ] ℂ), ∃ c : ℝ, ∀ z ∈ D,
      ‖ℓ (A (sliceUnitaryPoint T z) v)‖ ≤ c * ‖b.val (sliceUnitaryPoint T z)‖) :
    letI := T.topology
    ∃ (d b₀ : RegularFunction T Unit) (Q : ParameterCharacter T Unit → V →ₗ[ℂ] W),
      b = d * b₀ ∧
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit)) (fun χ => Q χ.val) ∧
      (∀ χ, A χ = d.val χ • Q χ) ∧
      (∀ χ : ParameterCharacter T Unit,
        ‖(sliceCharacterCoordinate T χ : ℂ)‖ = 1 → b₀.val χ ≠ 0) := by
  let := T.topology
  obtain ⟨n, den, hden⟩ := exists_slicePolynomial T b
  have hden_ne_zero : den ≠ 0 := by
    obtain ⟨χ, hχ⟩ := hb
    intro he
    have hv := hden χ
    rw [he, Polynomial.eval_zero] at hv
    exact (mul_ne_zero hχ (pow_ne_zero _ (sliceCharacterCoordinate T χ).ne_zero)) hv.symm
  obtain ⟨⟨den₀, hfactor, hden₀⟩, hdiv⟩ := unitCircleRootFactor_spec den hden_ne_zero
  let r := unitCircleRootFactor den
  change den = r * den₀ at hfactor
  have hr : r ≠ 0 := by
    intro h
    exact hden_ne_zero (by rw [hfactor, h, zero_mul])
  let d := sliceLaurentEval T r.toLaurent
  let b₀ := shiftedSlicePolynomial T n den₀
  have hd : Dense {χ : (Set.univ : Set (ParameterCharacter T Unit)) | d.val χ.val ≠ 0} := by
    have he (χ : ParameterCharacter T Unit) :
        d.val χ = r.eval (sliceCharacterCoordinate T χ : ℂ) :=
      sliceLaurentEval_toLaurent T r χ
    simp_rw [he]
    exact (dense_slicePolynomial_ne_zero T r hr).preimage
      isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap
  have htest (v : V) (ℓ : W →ₗ[ℂ] ℂ) :
      ∃ a : RegularFunction T Unit, ∀ χ : (Set.univ : Set (ParameterCharacter T Unit)),
        d.val χ.val * a.val χ.val = ℓ (A χ.val v) := by
    obtain ⟨a, ha⟩ := (isPolynomialOn_scalar_iff _).mp ((hA v).linearMap ℓ)
    obtain ⟨m, num, hnum⟩ := exists_slicePolynomial T a
    obtain ⟨c, hc⟩ := hbound v ℓ
    have hpoly_bound : ∀ z : Circle, ‖num.eval (z : ℂ)‖ ≤ c * ‖den.eval (z : ℂ)‖ := by
      apply norm_le_of_dense (fun z : Circle => num.eval (z : ℂ))
        (fun z : Circle => den.eval (z : ℂ))
        (num.continuous.comp continuous_subtype_val)
        (den.continuous.comp continuous_subtype_val) D hD c
      intro z hz
      rw [norm_slicePolynomial_on_circle T a m num hnum,
        norm_slicePolynomial_on_circle T b n den hden, ← ha ⟨sliceUnitaryPoint T z, trivial⟩]
      exact hc z hz
    obtain ⟨q, hq⟩ : r ∣ num := hdiv num c hpoly_bound
    refine ⟨shiftedSlicePolynomial T m q, fun χ => ?_⟩
    change (sliceLaurentEval T r.toLaurent).val χ.val * _ = _
    rw [sliceLaurentEval_toLaurent, shiftedSlicePolynomial_val, ← mul_assoc,
      ← Polynomial.eval_mul, ← hq]
    exact (undo_slicePolynomial_shift T a m num χ.val (hnum χ.val)).trans (ha χ).symm
  obtain ⟨Q, hQ, hdivide⟩ := exists_polynomial_operator_quotient_of_linear_tests
    d hd (fun χ => A χ.val) hA htest
  let Q₀ (χ : ParameterCharacter T Unit) := Q ⟨χ, trivial⟩
  refine ⟨d, b₀, Q₀, ?_, ?_, fun χ => hdivide ⟨χ, trivial⟩, ?_⟩
  · apply Subtype.ext
    funext χ
    change b.val χ = (sliceLaurentEval T r.toLaurent).val χ * (shiftedSlicePolynomial T n den₀).val χ
    rw [sliceLaurentEval_toLaurent, shiftedSlicePolynomial_val, ← mul_assoc,
      ← Polynomial.eval_mul, ← hfactor]
    exact (undo_slicePolynomial_shift T b n den χ (hden χ)).symm
  · exact hQ
  · intro χ hχ
    let z : Circle := ⟨(sliceCharacterCoordinate T χ : ℂ), mem_sphere_zero_iff_norm.mpr hχ⟩
    change (shiftedSlicePolynomial T n den₀).val χ ≠ 0
    rw [shiftedSlicePolynomial_val]
    exact mul_ne_zero (hden₀ z) (zpow_ne_zero _ (sliceCharacterCoordinate T χ).ne_zero)

end Langlands.NormalizedIntertwining
