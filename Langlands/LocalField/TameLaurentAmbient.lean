import Langlands.LocalField.TameLaurentCoordinates
import Langlands.LocalField.TameLaurentGenerator

/-! # A lift of the rotation to the separable closure -/

noncomputable section

open Module

namespace Langlands.LocalField.TameLaurent

universe u

/-- A rotation of a finite tame subextension admits an absolute Galois lift. -/
theorem ambientGenerator (K : Type u) [Field K] [IsAlgClosed K]
    (E : IntermediateField (LaurentSeries K) (SeparableClosure (LaurentSeries K)))
    [FiniteDimensional (LaurentSeries K) E] (he : (finrank (LaurentSeries K) E : K) ≠ 0)
    (ζ : K) (hζ : IsPrimitiveRoot ζ (finrank (LaurentSeries K) E)) :
    AmbientGeneratorStatement K E he ζ hζ := by
  obtain ⟨c⟩ := coordinates K E he
  obtain ⟨hg, σ, hσ⟩ := generator c ζ hζ
  obtain ⟨g, hgσ⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure (LaurentSeries K)) σ
  refine ⟨hg, c, σ, g, hσ, fun x => ?_⟩
  rw [← hgσ, AlgEquiv.restrictNormalHom_apply]

end Langlands.LocalField.TameLaurent
