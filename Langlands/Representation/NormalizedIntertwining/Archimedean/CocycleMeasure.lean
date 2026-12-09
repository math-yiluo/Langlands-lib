import Langlands.Representation.NormalizedIntertwining.Archimedean.CocyclePresentations
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-! # Changing the additive Haar measure of a presentation -/

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.HarmonicAnalysis

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {σ : Equiv.Perm (Fin B.length)}

/-- The integration coordinates for an adjacent swap form one rectangular block. -/
theorem card_inversionCoordinates_simpleReflection {k k' : Fin B.length}
    (hk : k.val + 1 = k'.val) :
    Fintype.card (InversionCoordinates B (simpleReflection k k')) = B.size k * B.size k' := by
  let r := simpleReflection k k'
  change Fintype.card (InversionCoordinates B r) = _
  have hr : r.symm = r := by simp [r, simpleReflection]
  have hklt : k < k' := by omega
  let ij : InvertedPair B r := ⟨⟨(k, k'), hklt⟩, by simpa [r, simpleReflection] using hklt⟩
  have hinv : permutationInversions B.length r = {(k, k')} :=
    permutationInversions_swap_adjacent hk.symm
  have huniv : (Finset.univ : Finset (InvertedPair B r)) = {ij} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext (Subtype.ext ?_)
    have h := (mem_permutationInversions_iff B.length r.symm p.1.1).2 ⟨p.1.2, p.2⟩
    rw [hr, hinv] at h
    exact Finset.mem_singleton.mp h
  simp only [InversionCoordinates, Fintype.card_sigma, huniv, Finset.sum_singleton,
    Fintype.card_prod, Fintype.card_fin]
  change B.size (r.symm k) * B.size (r.symm k') = _
  simp [r, simpleReflection, Nat.mul_comm]

private theorem measure_pi_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0∞} (h : ν = c • μ) :
    (Measure.pi fun _ : ι => ν) = c ^ Fintype.card ι • (Measure.pi fun _ : ι => μ) := by
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, Measure.pi_pi]
  simp [h, Measure.smul_apply, Finset.prod_mul_distrib]

variable [MeasurableSpace F]

/-- Rescaling the coordinate measure rescales the value by the corresponding
power of the additive measure scale. The denominator is preserved. -/
theorem exists_rescaled_unnormalizedPresentation {μ ν : AdditiveHaarMeasure F} {c : ℝ≥0}
    (hc : c ≠ 0) (hμν : ν.measure = (c : ℝ≥0∞) • μ.measure)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsUnnormalizedPresentation ν σ π P) :
    ∃ U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      U.den = P.den ∧ IsUnnormalizedPresentation μ σ π U ∧
        ∀ s, (U.value s).1 =
          ((c : ℂ) ^ Fintype.card (InversionCoordinates B σ))⁻¹ • (P.value s).1 := by
  let ι := InversionCoordinates B σ
  let l := (c : ℂ) ^ Fintype.card ι
  have hl : l ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc)
  let U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { P with
      chartNumerator := fun s => l⁻¹ • P.chartNumerator s
      chartNumerator_differentiable := fun φ k m =>
        (differentiable_const l⁻¹).mul (P.chartNumerator_differentiable φ k m)
      num := fun s => l⁻¹ • P.num s
      chart := by
        intro s f
        change compactRestriction (l⁻¹ • (P.num s).1 f) =
          l⁻¹ • P.chartNumerator s (compactRestriction f)
        rw [map_smul, P.chart] }
  have hUval (s) : (U.value s).1 = l⁻¹ • (P.value s).1 := by
    change (P.den s)⁻¹ • (l⁻¹ • (P.num s).1) = l⁻¹ • ((P.den s)⁻¹ • (P.num s).1)
    exact smul_comm _ _ _
  refine ⟨U, rfl, ?_, hUval⟩
  obtain ⟨b, hb⟩ := hP
  refine ⟨b, fun s hs => ⟨(hb s hs).1, fun f g => ?_⟩⟩
  let p (x : ι → F) := f.1 ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
  obtain ⟨hi, hv⟩ := (hb s hs).2 f g
  change Integrable p (Measure.pi fun _ : ι => ν.measure) at hi
  change (∫ x, p x ∂(Measure.pi fun _ : ι => ν.measure)) = ((P.value s).1 f).1 g at hv
  rw [measure_pi_smul_const hμν] at hi hv
  have hne : ((c : ℝ≥0∞) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hc)
  have hfin : ((c : ℝ≥0∞) ^ Fintype.card ι) ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.coe_ne_top
  refine ⟨(integrable_smul_measure hne hfin).mp hi, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_pow, ENNReal.coe_toReal] at hv
  change Complex.ofReal ((c : ℝ) ^ Fintype.card ι) *
    (∫ x, p x ∂(Measure.pi fun _ : ι => μ.measure)) = ((P.value s).1 f).1 g at hv
  rw [Complex.ofReal_pow] at hv
  change (∫ x, p x ∂(Measure.pi fun _ : ι => μ.measure)) = ((U.value s).1 f).1 g
  rw [hUval]
  change _ = l⁻¹ * ((P.value s).1 f).1 g
  rw [← hv, inv_mul_cancel_left₀ hl]

end

end Langlands.NormalizedIntertwining.Archimedean
