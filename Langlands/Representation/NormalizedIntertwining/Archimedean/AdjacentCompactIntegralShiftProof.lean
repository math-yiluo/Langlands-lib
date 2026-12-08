import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactIntegralShift
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactExponentShiftProof

/-! # Equal adjacent differences for convergent archimedean intertwining integrals -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory

/-- Transport the convergent integral across a shift constant on the exchanged slots. -/
theorem adjacentCompactIntegralShift : AdjacentCompactIntegralShiftStatement := by
  intro F _ _ N B l hl
  dsimp only
  intro μ π s t hst Aₛ Aₜ hs ht f
  let σ := B.adjacentSwap l hl
  have hd : (t - s) ⟨l, by omega⟩ = (t - s) ⟨l + 1, hl⟩ := by
    change t ⟨l, by omega⟩ - s ⟨l, by omega⟩ = t ⟨l + 1, hl⟩ - s ⟨l + 1, hl⟩
    linear_combination -hst
  apply Subtype.ext
  funext g
  rw [← (ht (changeExponents B π s t f) g).2]
  let argument (x : InversionCoordinates B σ → F) :=
    (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g
  let weight := exponentWeight (permutedShape B σ)
    (permutedParameter σ t - permutedParameter σ s) g
  change (∫ x, exponentWeight B (t - s) (argument x) * f.val (argument x)
    ∂(Measure.pi fun _ => μ.measure)) = weight * (Aₛ.val f).val g
  have hweight (x : InversionCoordinates B σ → F) :
      exponentWeight B (t - s) (argument x) = weight :=
    adjacentCompactExponentShift B l hl (t - s) hd x g
  simp_rw [hweight]
  rw [integral_const_mul]
  exact congrArg (weight * ·) (hs f g).2

end Langlands.NormalizedIntertwining.Archimedean
