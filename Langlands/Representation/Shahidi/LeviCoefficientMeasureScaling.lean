import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-! # Rescaling the measures in the Levi local coefficient

This formalizes homogeneity in the measures of equations (0.1)–(0.3) in
Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)* (1984), §0, p. 72. -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

universe uF uG uV

namespace Langlands.HarmonicAnalysis

/-- Scaling the measure in a stabilized integral keeps both thresholds. -/
theorem HasActionStableIntegral.smul_measure
    {X : Type uF} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    {G : Type uG} [Group G] [TopologicalSpace G] [DistribMulAction G X]
    {μ : Measure X} {f : X → ℂ} {z : ℂ}
    (h : HasActionStableIntegral G μ f z) (b : ℝ≥0) :
    HasActionStableIntegral G (b • μ) f ((b : ℝ) • z) := by
  obtain ⟨Γ, hΓ, K, hK, hf⟩ := h
  refine ⟨Γ, hΓ, K, hK, fun L hL hKL hs => ?_⟩
  obtain ⟨hi, hv⟩ := hf L hL hKL hs
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, ← Measure.coe_nnreal_smul, Measure.restrict_smul]
    exact hi.smul_measure ENNReal.coe_ne_top
  · rw [← Measure.coe_nnreal_smul, Measure.restrict_smul, integral_smul_measure,
      ENNReal.coe_toReal, hv]

/-- Scaling the measure in a smooth weak integral scales its representing vector. -/
theorem SmoothWeakIntegral.HasIntegral.smul_measure
    {X : Type uF} [MeasurableSpace X] {G : Type uG} [Group G] [TopologicalSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {μ : Measure X} {f : X → V} {v : V}
    (h : SmoothWeakIntegral.HasIntegral ρ μ f v) (a : ℝ≥0) :
    SmoothWeakIntegral.HasIntegral ρ (a • μ) f (((a : ℝ) : ℂ) • v) := by
  intro ℓ
  obtain ⟨hi, hv⟩ := h ℓ
  refine ⟨?_, ?_⟩
  · rw [← Measure.coe_nnreal_smul]
    exact hi.smul_measure ENNReal.coe_ne_top
  · rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, hv, map_smul,
      smul_eq_mul]

end Langlands.HarmonicAnalysis

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg RankinSelberg.RationalEvaluation

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
variable {H : Type uG} [Group H] [TopologicalSpace H]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {m n : ℕ} {ψ : UnitaryAdditiveCharacter F} {ρ : Representation ℂ H V}
variable {ℓ ℓ' : V →ₗ[ℂ] ℂ}
variable {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F)}
variable {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F)}

/-- The source Jacquet integral scales with its measure. -/
theorem HasLeviJacquetIntegral.smul_measure
    {f : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V} {z : ℂ}
    (h : HasLeviJacquetIntegral m n ψ ℓ μJ f z) (b : ℝ≥0) :
    HasLeviJacquetIntegral m n ψ ℓ (b • μJ) f (((b : ℝ) : ℂ) * z) := by
  have hs : HasActionStableIntegral _ μJ (jacquetIntegrand m n ψ ℓ f) z := h
  simpa only [HasLeviJacquetIntegral, Complex.real_smul, smul_eq_mul] using hs.smul_measure b

/-- Rescaling the intertwining, source and target measures by `a`, `b` and `b'`
multiplies the value of the local coefficient by `b / (a * b')`. -/
theorem SatisfiesLeviLocalCoefficientEquation.smul_measures
    {f : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V} {c : ℂ}
    (h : SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c)
    {a b b' : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' (a • μ) (b • μJ) (b' • μJ') f
      ((((b : ℝ) : ℂ) / (((a : ℝ) : ℂ) * ((b' : ℝ) : ℂ))) * c) := by
  obtain ⟨hc, A, z, z', hA, hz, hz', hEq⟩ := h
  have haC : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbC : ((b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb
  have hb'C : ((b' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb'
  refine ⟨mul_ne_zero (div_ne_zero hbC (mul_ne_zero haC hb'C)) hc,
    ((a : ℝ) : ℂ) • A, ((b : ℝ) : ℂ) * z, ((b' : ℝ) : ℂ) * (((a : ℝ) : ℂ) * z'),
    fun g => (hA g).smul_measure a, hz.smul_measure b, ?_, ?_⟩
  · have ht : HasActionStableIntegral _ μJ' (swappedJacquetIntegrand m n ψ ℓ' A) z' := hz'
    have hs := (ht.smul (((a : ℝ) : ℂ))).smul_measure b'
    simpa only [HasLeviSwappedJacquetIntegral, ← map_smul (swappedJacquetIntegrand m n ψ ℓ'),
      Complex.real_smul, smul_eq_mul] using hs
  · rw [hEq]
    field_simp

/-- The change of measure holds for the rational local coefficient and preserves
regularity throughout its original right half-plane. -/
theorem IsLeviLocalCoefficient.smul_measures
    {q : ℕ} {S : ℂ → Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V)}
    {C : RatFunc ℂ} (h : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C)
    {a b b' : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' (a • μ) (b • μJ) (b' • μJ') q S
      ((((b : ℝ) : ℂ) / (((a : ℝ) : ℂ) * ((b' : ℝ) : ℂ))) • C) := by
  let k : ℂ := ((b : ℝ) : ℂ) / (((a : ℝ) : ℂ) * ((b' : ℝ) : ℂ))
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun s hs => ?_⟩
  obtain ⟨hC, ⟨f, hf, z, hz, hz0⟩, hEq⟩ := hd s hs
  let t := spectralPoint q s
  have hK : RegularAt (RatFunc.C k) t := by simp [RegularAt]
  change RegularAt C t at hC
  refine ⟨?_, ⟨f, hf, ((b : ℝ) : ℂ) * z, hz.smul_measure b,
    mul_ne_zero (by exact_mod_cast hb) hz0⟩, ?_⟩
  · change RegularAt (k • C) t
    rw [RatFunc.smul_eq_C_mul]
    exact hK.mul hC
  · intro g hg
    change SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' (a • μ) (b • μJ)
      (b' • μJ') g (RatFunc.eval (RingHom.id ℂ) t (k • C))
    rw [RatFunc.smul_eq_C_mul, eval_mul hK hC, RatFunc.eval_C, RingHom.id_apply]
    exact (hEq g hg).smul_measures ha hb hb'

end Langlands.Shahidi

namespace Langlands.PadicField.TopologicalData

open Shahidi HarmonicAnalysis

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
variable {m n : ℕ}
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
variable {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
variable [MeasurableSpace F.Carrier]
variable {ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier}
variable {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
variable {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}

/-- Rescaling the three measures gives the same scalar change for every choice
of the inducing Whittaker forms. -/
theorem IsLeviShahidiLocalCoefficient.smul_measures {C : RatFunc ℂ}
    (h : T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C)
    {a b b' : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ (a • μ) (b • μJ) (b' • μJ')
      ((((b : ℝ) : ℂ) / (((a : ℝ) : ℂ) * ((b' : ℝ) : ℂ))) • C) := by
  let := T.topology
  obtain ⟨hforms, hC⟩ := h
  refine ⟨hforms, fun ℓ₁ h₁ ℓ₂ h₂ h₁₀ h₂₀ => ?_⟩
  have hFor := hC ℓ₁ h₁ ℓ₂ h₂ h₁₀ h₂₀
  unfold IsLeviShahidiLocalCoefficientFor at hFor ⊢
  exact hFor.smul_measures ha hb hb'

/-- A common rescaling of the two Jacquet measures preserves the local coefficient. -/
theorem IsLeviShahidiLocalCoefficient.smul_jacquet_measures {C : RatFunc ℂ}
    (h : T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C)
    {b : ℝ≥0} (hb : b ≠ 0) :
    T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ (b • μJ) (b • μJ') C := by
  have hbC : ((b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb
  simpa [hbC] using h.smul_measures (a := 1) one_ne_zero hb hb

end Langlands.PadicField.TopologicalData
