import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionGeometry

/-!
# Absolute convergence of intertwining integrals from one growth exponent

If one exponent bounds the growth of all `K`-finite functions of each irreducible admissible
block, the integrability of majorants gives one threshold `c` beyond which the intertwining
integral of every `K`-finite function of `I(π, s)` converges absolutely.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F] {N : ℕ} {B : BlockShape N}

/-- One threshold `c` for the absolute convergence of the intertwining integral for `σ` of all
`K`-finite functions of `I(π, s)`, for every `s` with `Re(s_i - s_j) > c` on the inversions of
`σ`. -/
theorem exists_integrable_intertwiningIntegrand (hA : BlockUniformModerateGrowthFor F)
    (hMaj : IntertwiningMajorantIntegrabilityFor F) (μ : AdditiveHaarMeasure F)
    (π : Blocks F B) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
      ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F),
        Integrable (fun x : InversionCoordinates B σ → F =>
          (f : Langlands.GeneralLinear N F → ℂ)
            ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure) := by
  obtain ⟨c₀, hc₀⟩ := exists_uniform_inducedGrowth hA π hπ
  obtain ⟨c, hc⟩ := hMaj μ N B σ c₀
  refine ⟨c, fun s hs f g => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hc₀ s f
  have hf : Continuous (f : Langlands.GeneralLinear N F → ℂ) := f.2.1.1.continuous
  have hlam : ∀ ij ∈ permutationInversions B.length σ,
      c < (fun i => (s i).re) ij.1 - (fun i => (s i).re) ij.2 := fun ij hij => by
    have h := hs ij hij
    rwa [Complex.sub_re] at h
  have hC1 : 0 < C + 1 := by linarith
  have hbound : ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F),
      u ∈ B.unipotentSubgroup F → ∀ k ∈ unitaryCompact F N,
        |(C + 1)⁻¹ * ‖(f : Langlands.GeneralLinear N F → ℂ) (B.leviEmbedding F m * u * k)‖| ≤
          (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
              ((fun i => (s i).re) i + blockHalfExponent B.size i)) *
            unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀ := by
    intro m u hu k hk
    have hP : 0 ≤ (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
        ((fun i => (s i).re) i + blockHalfExponent B.size i)) *
          unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀ :=
      mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_unitHeight _)) _)
    have h := hC m u hu k hk
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hC1.le) (norm_nonneg _)),
      inv_mul_le_iff₀ hC1]
    nlinarith
  have hint := hc (fun i => (s i).re) hlam
    (fun g => (C + 1)⁻¹ * ‖(f : Langlands.GeneralLinear N F → ℂ) g‖)
    (continuous_const.mul hf.norm) hbound g
  have hmeas : AEStronglyMeasurable (fun x : InversionCoordinates B σ → F =>
      (f : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
      (Measure.pi fun _ => μ.measure) :=
    (hf.comp ((continuous_const.mul (continuous_inversionRadical B σ)).mul
      continuous_const)).aestronglyMeasurable
  refine (integrable_norm_iff hmeas).mp ?_
  refine (hint.const_mul (C + 1)).congr (Filter.Eventually.of_forall fun x => ?_)
  change (C + 1) * ((C + 1)⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ hC1.ne', one_mul]

end Langlands.NormalizedIntertwining.Archimedean
