import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs

/-!
# Independence of the archimedean compact picture from the parameter

The compact pictures of the `K`-finite functions of `I(π, s)` do not depend on `s`:
`changeExponents B π s t` carries `I(π, s)` to `I(π, t)` and keeps the compact restriction
fixed, so each range of `compactRestriction` lies in the other.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

/-- Over any `RCLike` field, the range of the compact restriction of `I(π, s)` does not depend
on `s`. -/
theorem compactPictureParameterIndependenceFor (F : Type) [RCLike F] :
    CompactPictureParameterIndependenceFor F := by
  have hle : ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s t : Fin B.length → ℂ),
      LinearMap.range (compactRestriction (π := π) (s := s)) ≤
        LinearMap.range (compactRestriction (π := π) (s := t)) := by
    rintro N B π s t _ ⟨f, rfl⟩
    exact ⟨changeExponents B π s t f, compactRestriction_changeExponents B π s t f⟩
  intro N B π s t
  exact le_antisymm (hle N B π s t) (hle N B π t s)

/-- The range of the compact restriction of `I(π, s)` does not depend on `s`, over `ℝ` and
over `ℂ`. -/
theorem compactPictureParameterIndependence : CompactPictureParameterIndependence :=
  ⟨compactPictureParameterIndependenceFor ℝ, compactPictureParameterIndependenceFor ℂ⟩

end Langlands.NormalizedIntertwining.Archimedean
