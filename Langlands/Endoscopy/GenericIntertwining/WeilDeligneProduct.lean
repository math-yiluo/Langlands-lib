import Langlands.LocalFactor.CommonClosureWeilDeligne
import Langlands.WeilDeligne.Dual
import Langlands.VirtualRepresentation.ExactDeterminant

/-! # The contragredient product with monodromy -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open CommonClosureWeilDeligne CommonClosureSpectral NonabelianSystem VirtualRepresentation

universe u v

/-- The product of epsilon factors at `s` and `1 - s` for mutually dual
Weil–Deligne pairs, both taken with the same additive character and
self-dual measure. At the center this gives the factor for opposite weights
in AGIKMS, proof of Lemma A.6.1. -/
def WeilDeligneProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,v} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
    ∀ (A B : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
      (hB : B.toFiniteRepresentation.IsContinuous),
      WeilDeligneRepresentation.Equiv A.dual B →
      ∀ (Φ : GeometricFrobenius F E) (s : ℂ),
        conditionalEpsilonValue F e ε hε E ψ μ.val A hA Φ s *
          conditionalEpsilonValue F e ε hε E ψ μ.val B hB Φ (1 - s) =
          ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
            (underlyingClass F E A hA) w

end Langlands.Endoscopy.GenericIntertwining
