import Langlands.BaseChange.RadicalConjugationPushforward
import Langlands.BaseChange.CyclicInductionInducedLiftSupport
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular

/-! # Ordinary parabolic orbital descent at nonarchimedean places -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands TraceFormula QuotientIntegration TwistedVanDijk

universe u

attribute [local instance] LocalFieldTopology.t2Space
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

local notation "G" => GeneralLinear n F
local notation "M" => B.Levi F
local notation "K" => integralGL F n
local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
local notation "H[" d "]" => glCentralizer (B.leviEmbedding F d)

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]

/-- For compatible ambient and Levi quotient measures with the same centralizer measure,
the normalized constant term gives ordinary orbital descent at a regular Levi point.
The ambient Haar measure gives the standard maximal compact subgroup volume one. -/
def NonarchimedeanParabolicOrbitalDescentStatement (μG : Measure G) [μG.IsHaarMeasure] : Prop :=
  μG K = 1 →
  ∀ (d : M), IsRegularSemisimple (B.leviEmbedding F d) →
    ∀ (μA : Measure A[d]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
      (μH : Measure H[d]) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (νA : Measure (LeftQuotient A[d])) (νH : Measure (LeftQuotient H[d])),
    IsCompatible A[d] (orbitalDescentLeviHaar F B) μA νA → IsCompatible H[d] μG μH νH →
    μA.map (fun x : A[d] => B.leviEmbedding F x.val) = μH.map (fun x : H[d] => x.val) →
    ∀ (φ : SchwartzBruhat G),
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (relativeParabolicDiscriminant B F d)) : ℂ) *
          orbitalIntegral (B.leviEmbedding F d) νH ⇑φ =
        orbitalIntegral d νA ⇑(normalizedParabolicConstantTerm F B φ)

set_option maxHeartbeats 1300000 in
theorem nonarchimedeanParabolicOrbitalDescent (μG : Measure G) [μG.IsHaarMeasure] :
    NonarchimedeanParabolicOrbitalDescentStatement B μG := by
  intro hK d hd μA _ _ μH _ _ νA νH hνA hνH hMeasures φ
  let g := B.leviEmbedding F d
  have hC := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd
  let e := leviCentralizerEquiv B d hC
  have hmap : μA.map e = μH := by
    have hClosed : IsClosed (H[d] : Set G) :=
      isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
    apply hClosed.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    exact (Measure.map_map continuous_subtype_val.measurable e.continuous.measurable).trans
      hMeasures
  let c : ℝ≥0 := (NNReal.sqrt (residueAbsoluteNNReal F
    (relativeParabolicDiscriminant B F d)))⁻¹
  have hD : relativeParabolicDiscriminant B F d ≠ 0 :=
    relativeParabolicDiscriminant_ne_zero B hd
  have hpush (a : M) : let x := a⁻¹ * d * a
      (orbitalDescentRadicalHaar (E := F) B).map
          (twistedRadicalFibre (1 : F ≃ₐ[F] F) B x) =
        (c * NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B x : ℝ≥0)) •
          orbitalDescentRadicalHaar (E := F) B := by
    let x := a⁻¹ * d * a
    have hx : relativeParabolicDiscriminant B F x = relativeParabolicDiscriminant B F d :=
      by simpa only [x, inv_inv] using relativeParabolicDiscriminant_conj B F a⁻¹ d
    have h := radicalConjugationPushforward F n B (orbitalDescentRadicalHaar (E := F) B) x
      (by rw [hx]; exact hD)
    rw [hx] at h
    exact h
  let κ : Fˣ →* Circle := 1
  have hκ : Continuous κ := continuous_const
  have hωG : ∀ t ∈ H[d], (κ.comp GeneralLinear.determinant) t = 1 := fun _ _ => rfl
  have hωM : ∀ t ∈ A[d], leviKappaCharacter κ B t = 1 := fun _ _ => rfl
  have h := weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward B κ hκ d hd
    hC hωG hωM μG μH νH hνH μA hmap νA hνA c hpush φ
  rw [weightedOrbitalIntegral_eq_orbitalIntegral _ (fun _ => rfl),
    weightedOrbitalIntegral_eq_orbitalIntegral _ (fun _ => rfl)] at h
  have hCT : kappaParabolicConstantTerm F B κ hκ φ =
      normalizedParabolicConstantTerm F B φ := by
    ext x
    rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
    simp only [κ, MonoidHom.one_apply, Circle.coe_one, one_mul]
  rw [hCT, measureReal_def, hK, ENNReal.toReal_one, Complex.ofReal_one, one_mul] at h
  let D := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
    (relativeParabolicDiscriminant B F d))
  have hDpos : 0 < D := Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hD)
  have hc : (c : ℂ) = (D : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact congrArg Complex.ofReal (by simp only [c, D, NNReal.coe_inv, Real.coe_sqrt]; rfl)
  rw [h, hc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hDpos.ne'), one_mul]

end Langlands.BaseChange
