import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionInducingCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure

/-!
# Levi slices of the inversion integral

The change of variables by a Levi element cancels the change of inducing
character, so the slice of the integral is the integral of the source slice.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}

/-- In the target Levi coordinates the inversion integral is the integral of the source slice,
with base point independent of the Levi argument. -/
theorem slice_inversionIntegral (μ : Measure F) [μ.IsAddHaarMeasure]
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ} (hf : Continuous f)
    (g : Langlands.GeneralLinear N F) (m : B.Levi F) :
    slice (permutedShape B σ) (permutedParameter σ s)
        (fun h => ∫ x : InversionCoordinates B σ → F,
          f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
            ∂(Measure.pi fun _ => μ)) g (fun i => m (σ⁻¹ i)) =
      ∫ x : InversionCoordinates B σ → F,
        slice B s f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g) m
          ∂(Measure.pi fun _ => μ) := by
  let A := permutedShape B σ
  let m' : A.Levi F := fun i => m (σ⁻¹ i)
  let w := weylRepresentative F B σ
  let L := B.leviEmbedding F m
  let L' := A.leviEmbedding F m'
  let φ (n : Langlands.GeneralLinear N F) := f (L * (w⁻¹ * n * g))
  have hφ : Continuous φ :=
    hf.comp (continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const))
  have hconj : w * L * w⁻¹ = L' := weylRepresentative_conj_leviEmbedding B σ m
  have hcomm : L * w⁻¹ = w⁻¹ * L' := by
    rw [← hconj]
    group
  have hrearr (n : Langlands.GeneralLinear N F) :
      w⁻¹ * n * (L' * g) = L * (w⁻¹ * (L'⁻¹ * n * L') * g) := by
    symm
    calc
      _ = (L * w⁻¹) * (L'⁻¹ * n * L') * g := by simp only [mul_assoc]
      _ = _ := by rw [hcomm]; group
  change (inducingCharacter A (permutedParameter σ s) m')⁻¹ *
      (∫ x, f (w⁻¹ * inversionRadical F B σ x * (L' * g)) ∂(Measure.pi fun _ => μ)) =
    ∫ x, (inducingCharacter B s m)⁻¹ * φ (inversionRadical F B σ x)
      ∂(Measure.pi fun _ => μ)
  simp_rw [hrearr]
  change (inducingCharacter A (permutedParameter σ s) m')⁻¹ *
      (∫ x, φ (L'⁻¹ * inversionRadical F B σ x * L') ∂(Measure.pi fun _ => μ)) = _
  rw [integral_inversionRadical_inv_leviConj B σ μ m' φ hφ, integral_const_mul,
    Algebra.smul_def, ← mul_assoc]
  let d : ℂ := ((inversionConjugationFactor B σ m' : ℝ≥0) : ℝ)
  change ((inducingCharacter A (permutedParameter σ s) m')⁻¹ * d) * _ = _
  have hchar : inducingCharacter A (permutedParameter σ s) m' =
      d * inducingCharacter B s m := inducingCharacter_permuted_eq B σ s m
  have ht := inducingCharacter_ne_zero (B := A) (permutedParameter σ s) m'
  have hs := inducingCharacter_ne_zero s m
  rw [hchar] at ht ⊢
  congr 1
  field_simp [left_ne_zero_of_mul ht, hs]

/-- Output slices of a convergent standard intertwining operator are given by the source
slices at the points in the inversion integral. -/
theorem IsIntertwiningIntegral.slice_eq_integral {μ : AdditiveHaarMeasure F}
    {π : Blocks F B} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (f : inducedKFinite π s)
    (g : Langlands.GeneralLinear N F) (m : B.Levi F) :
    slice (permutedShape B σ) (permutedParameter σ s)
        ((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
          (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)
        g (fun i => m (σ⁻¹ i)) =
      ∫ x : InversionCoordinates B σ → F,
        slice B s (↑f : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g) m
          ∂(Measure.pi fun _ => μ.measure) := by
  have hf : (↑f : Langlands.GeneralLinear N F → ℂ) ∈ inducedSpace π s := f.property.1
  have hAf : (((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
      (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)) = _ :=
    funext fun h => (hA f h).2.symm
  rw [hAf]
  exact slice_inversionIntegral μ.measure s hf.1.continuous g m

end Langlands.NormalizedIntertwining.Archimedean
