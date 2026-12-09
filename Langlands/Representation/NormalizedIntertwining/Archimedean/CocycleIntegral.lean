import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleHaar

/-! # Composition of convergent archimedean intertwining integrals -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear HarmonicAnalysis MeasureTheory

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
variable {N : ℕ} {B : BlockShape N}

private def inversionArgument (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F) (g : GeneralLinear N F) : GeneralLinear N F :=
  (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g

/-- In a length-additive composition, three convergent standard intertwining integrals satisfy
the composition identity. -/
theorem intertwiningIntegral_comp_of_length_additive
    (μ : AdditiveHaarMeasure F) (π : Blocks F B) (s : Fin B.length → ℂ)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {A₁ : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    {A₂ : InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s))}
    {A₃ : InducedMap π s (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) s)}
    (h₁ : IsIntertwiningIntegral μ σ π s A₁)
    (h₂ : IsIntertwiningIntegral (B := permutedShape B σ) μ τ (permutedBlocks σ π)
      (permutedParameter σ s) A₂)
    (h₃ : IsIntertwiningIntegral μ (τ * σ) π s A₃) :
    A₂.1.comp A₁.1 = A₃.1 := by
  let C := permutedShape B σ
  let X := InversionCoordinates B σ → F
  let Y := InversionCoordinates C τ → F
  let Z := InversionCoordinates B (τ * σ) → F
  let μ₁ : Measure X := Measure.pi fun _ => μ.measure
  let μ₂ : Measure Y := Measure.pi fun _ => μ.measure
  let μ₃ : Measure Z := Measure.pi fun _ => μ.measure
  obtain ⟨c, hc, hrad⟩ := exists_inversionProduct B hlen μ.measure
  have harg (xy : X × Y) (g : GeneralLinear N F) :
      inversionArgument (τ * σ) (c xy) g =
        inversionArgument σ xy.1 (inversionArgument (B := C) τ xy.2 g) := by
    unfold inversionArgument
    rw [weylRepresentative_mul_of_length_additive F B hlen, hrad xy, mul_inv_rev]
    dsimp only [C]
    group
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  change ((A₂.1 (A₁.1 f) : inducedKFinite _ _) : GeneralLinear N F → ℂ) g =
    ((A₃.1 f : inducedKFinite _ _) : GeneralLinear N F → ℂ) g
  let total (z : Z) := (f : GeneralLinear N F → ℂ) (inversionArgument (τ * σ) z g)
  let fib (xy : X × Y) :=
    (f : GeneralLinear N F → ℂ)
      (inversionArgument σ xy.1 (inversionArgument (B := C) τ xy.2 g))
  have htotal : Integrable total μ₃ := (h₃ f g).1
  have hFib : total ∘ c = fib := funext fun xy => congrArg (f : GeneralLinear N F → ℂ) (harg xy g)
  have hc' : MeasurePreserving c (μ₁.prod μ₂) μ₃ := hc
  have hprod : Integrable fib (μ₁.prod μ₂) := hFib ▸ hc'.integrable_comp_of_integrable htotal
  have hmap : (∫ z, total z ∂μ₃) = ∫ xy, (total ∘ c) xy ∂(μ₁.prod μ₂) := by
    rw [← hc'.map_eq] at htotal ⊢
    exact integral_map hc'.measurable.aemeasurable htotal.aestronglyMeasurable
  rw [hFib] at hmap
  calc
    _ = ∫ y, (A₁.1 f : GeneralLinear N F → ℂ) (inversionArgument (B := C) τ y g) ∂μ₂ :=
      (h₂ (A₁.1 f) g).2.symm
    _ = ∫ y, ∫ x, fib (x, y) ∂μ₁ ∂μ₂ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => (h₁ f (inversionArgument (B := C) τ y g)).2.symm
    _ = ∫ xy, fib xy ∂(μ₁.prod μ₂) := (integral_prod_symm fib hprod).symm
    _ = ∫ z, total z ∂μ₃ := hmap.symm
    _ = _ := (h₃ f g).2

end Langlands.NormalizedIntertwining.Archimedean
