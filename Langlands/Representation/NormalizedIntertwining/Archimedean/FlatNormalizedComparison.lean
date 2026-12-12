import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-! # Archimedean intertwining integrals and normalized flat families -/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis MeasureTheory

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} {B : BlockShape N}

/-- The cleared comparison for every Haar normalization and the entire numerator on each
flat family in the compact picture. The real and complex places use their respective
Langlands parameter systems. -/
def FlatNormalizedComparisonStatement [BorelSpace F] (S : ParameterSystem F) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (a : Fˣ) (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (ds : Fin B.length → List S.Param)
    (P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)),
    IsBlockParameters S π ds →
    IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀ →
    (∀ s : Fin B.length → ℂ,
      (normalizingNumerator S σ ds s * P₀.den s) • P.num s =
        (P.den s * normalizingDenominator S σ ds a s) • P₀.num s) →
    (∃ c₀ : ℝ, ∀ μ : AdditiveHaarMeasure F, ∃ κ : ℝ≥0,
      0 < κ ∧ μ.measure = κ • (S.selfDualMeasure a).measure ∧
      ∀ s : Fin B.length → ℂ,
        (∀ ij ∈ permutationInversions B.length σ, c₀ < (s ij.1 - s ij.2).re) →
        ∀ A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s),
          IsIntertwiningIntegral μ σ π s A →
          (normalizingDenominator S σ ds a s * P.den s) • A =
            (((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates B σ) *
              normalizingNumerator S σ ds s) • P.num s) ∧
    ∀ φ : CompactChart F B,
      (∃ (t : Fin B.length → ℂ) (v : inducedKFinite π t), compactRestriction v = φ) →
      ∃ f : ∀ t : Fin B.length → ℂ, inducedKFinite π t,
        (∀ t, compactRestriction (f t) = φ) ∧
        (∀ t (v : inducedKFinite π t), compactRestriction v = φ → v = f t) ∧
        ∀ (s₀ u : Fin B.length → ℂ) (g : GeneralLinear N F),
          Differentiable ℂ (fun z : ℂ => ((P.num (s₀ + z • u)).val (f (s₀ + z • u))).val g)

/-- Rescaling the measure on the field rescales an intertwining integral by one factor
per inversion coordinate. -/
private theorem integral_eq_scaled [BorelSpace F] (μ μ₀ : AdditiveHaarMeasure F)
    (κ : ℝ≥0) (hκ : μ.measure = κ • μ₀.measure)
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B} {s : Fin B.length → ℂ}
    {A A₀ : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (hA₀ : IsIntertwiningIntegral μ₀ σ π s A₀) :
    A = ((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates B σ) • A₀ := by
  have : ProperSpace F := FiniteDimensional.proper_rclike F F
  have hscale : (Measure.pi fun _ : InversionCoordinates B σ => μ.measure) =
      κ ^ Fintype.card (InversionCoordinates B σ) •
        (Measure.pi fun _ : InversionCoordinates B σ => μ₀.measure) := by
    simp only [hκ, pi_nnreal_smul, Finset.prod_const, Finset.card_univ]
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  change (A.val f).val g = ((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates B σ) * (A₀.val f).val g
  have he := (hA f g).2
  rw [hscale, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, (hA₀ f g).2] at he
  simpa only [NNReal.coe_pow, Complex.ofReal_pow] using he.symm

/-- The archimedean comparison and flat evaluation for any archimedean parameter system. -/
theorem flatNormalizedComparison [BorelSpace F] (S : ParameterSystem F) :
    FlatNormalizedComparisonStatement S := by
  intro N B a σ π ds P₀ P _ hU hclear
  obtain ⟨c₀, hU⟩ := hU
  constructor
  · refine ⟨c₀, fun μ => ?_⟩
    have : ProperSpace F := FiniteDimensional.proper_rclike F F
    let μ₀ := S.selfDualMeasure a
    let κ := Measure.addHaarScalarFactor μ.measure μ₀.measure
    have hκ : μ.measure = κ • μ₀.measure := Measure.isAddLeftInvariant_eq_smul _ _
    refine ⟨κ, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, hκ, ?_⟩
    intro s hs A hA
    obtain ⟨hreg, hint⟩ := hU s hs
    let rnum := normalizingNumerator S σ ds s
    let rden := normalizingDenominator S σ ds a s
    let c : ℂ := ((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates B σ)
    have hreg' : P₀.den s ≠ 0 := hreg
    have hden : P₀.den s • P₀.value s = P₀.num s := by
      simp only [MeromorphicFamily.value, smul_smul, mul_inv_cancel₀ hreg', one_smul]
    have hn : (rden * P.den s) • P₀.value s = rnum • P.num s := by
      apply smul_right_injective _ hreg'
      change P₀.den s • ((rden * P.den s) • P₀.value s) = P₀.den s • (rnum • P.num s)
      rw [smul_comm (P₀.den s) (rden * P.den s), hden]
      simpa only [smul_smul, mul_comm rden (P.den s), mul_comm (P₀.den s) rnum] using
        (hclear s).symm
    change (rden * P.den s) • A = (c * rnum) • P.num s
    rw [integral_eq_scaled μ μ₀ κ hκ hA hint]
    change (rden * P.den s) • (c • P₀.value s) = (c * rnum) • P.num s
    rw [smul_comm (rden * P.den s) c, hn, smul_smul]
  · rintro φ ⟨t, v, hv⟩
    refine ⟨fun s => changeExponents B π t s v,
      fun s => (compactRestriction_changeExponents B π t s v).trans hv, ?_, ?_⟩
    · intro s w hw
      apply compactRestriction_injective s
      exact hw.trans (hv.symm.trans (compactRestriction_changeExponents B π t s v).symm)
    · intro s₀ u g
      have hd : Differentiable ℂ (permutedParameter (B := B) σ) :=
        differentiable_pi.mpr fun i => differentiable_apply (σ⁻¹ i)
      have hf := P.differentiable_num_eval_changeExponents hd t v g
      exact hf.comp ((differentiable_const s₀).add (differentiable_id.smul_const u))

end Langlands.NormalizedIntertwining.Archimedean
