import Langlands.LocalFactor.CommonClosureWeilDeligne
import Langlands.WeilDeligne.DirectSum

/-! # Epsilon factors of a direct sum of weight spaces -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open CommonClosureWeilDeligne NonabelianSystem

universe u v i

/-- The epsilon factor of a continuous Weil–Deligne pair identified with
a finite direct sum, including the empty sum and arbitrary index universes. -/
def WeightEpsilonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,v} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    {ι : Type i} [Fintype ι] (B : ι → Pair.{u,v} F E)
    (hB : ∀ j, (B j).toFiniteRepresentation.IsContinuous),
    WeilDeligneRepresentation.Equiv A (WeilDeligneRepresentation.directSum B) →
    ∀ (Φ : GeometricFrobenius F E) (s : ℂ),
      conditionalEpsilonValue F e ε hε E ψ μ A hA Φ s =
        ∏ j, conditionalEpsilonValue F e ε hε E ψ μ (B j) (hB j) Φ s

end Langlands.Endoscopy.GenericIntertwining
