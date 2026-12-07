import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonRefinementIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Length-additive products of archimedean inversion integrals

When the lengths of two permutations add, the inversion integral of the product
permutation is the iterated inversion integral, with the integral of the first
permutation on the inside.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean MeasureTheory

variable {F : Type} [RCLike F] {n : ℕ} (B : BlockShape n)

variable {v u : Equiv.Perm (Fin B.length)}
  (hlen : permutationInversionCount B.length (u * v) =
    permutationInversionCount B.length u + permutationInversionCount B.length v)

variable [MeasurableSpace F] [BorelSpace F]

include hlen in
/-- Absolute convergence is preserved by the radical product, and Fubini
evaluates the product integral by applying the `v` kernel first. -/
theorem inversionIntegral_mul (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] (f : Langlands.GeneralLinear n F → ℂ) (hf : Continuous f)
    (g : Langlands.GeneralLinear n F) :
    let μv := Measure.pi fun _ : InversionCoordinates B v => μ
    let μu := Measure.pi fun _ : InversionCoordinates (permutedShape B v) u => μ
    let μuv := Measure.pi fun _ : InversionCoordinates B (u * v) => μ
    let kernel (z : InversionCoordinates B (u * v) → F) :=
      f ((weylRepresentative F B (u * v))⁻¹ * inversionRadical F B (u * v) z * g)
    let first (x : InversionCoordinates B v → F) (y : Langlands.GeneralLinear n F) :=
      f ((weylRepresentative F B v)⁻¹ * inversionRadical F B v x * y)
    let second (y : InversionCoordinates (permutedShape B v) u → F) :=
      (weylRepresentative F (permutedShape B v) u)⁻¹ *
        inversionRadical F (permutedShape B v) u y * g
    (Integrable kernel μuv ↔ Integrable (fun z => first z.1 (second z.2)) (μv.prod μu)) ∧
      (Integrable kernel μuv →
        (∫ z, kernel z ∂μuv) = ∫ y, ∫ x, first x (second y) ∂μv ∂μu) := by
  intro μv μu μuv kernel first second
  obtain ⟨c, hc, hrad⟩ := exists_inversionProduct B hlen μ
  have hcomp : kernel ∘ c = fun z => first z.1 (second z.2) := by
    funext z
    dsimp [kernel, first, second]
    rw [weylRepresentative_mul_of_length_additive F B hlen, hrad]
    congr 1
    group
  have hcont : Continuous kernel :=
    hf.comp ((continuous_const.mul (continuous_inversionRadical B (u * v))).mul continuous_const)
  have hint : Integrable kernel μuv ↔ Integrable (kernel ∘ c) (μv.prod μu) :=
    (hc.integrable_comp hcont.aestronglyMeasurable).symm
  refine ⟨hcomp ▸ hint, fun h => ?_⟩
  calc
    ∫ z, kernel z ∂μuv = ∫ z, kernel (c z) ∂(μv.prod μu) := by
      have hmap : Measure.map c (μv.prod μu) = μuv := hc.map_eq
      rw [← hmap]
      exact integral_map hc.measurable.aemeasurable hcont.aestronglyMeasurable
    _ = ∫ z, first z.1 (second z.2) ∂(μv.prod μu) := by
      rw [← hcomp]
      rfl
    _ = ∫ y, ∫ x, first x (second y) ∂μv ∂μu :=
      integral_prod_symm _ ((hcomp ▸ hint).mp h)

end Langlands.NormalizedIntertwining.Archimedean
