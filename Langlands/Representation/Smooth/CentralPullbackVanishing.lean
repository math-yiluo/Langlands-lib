import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Smooth.FiniteLengthGrothendieck
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Vanishing of natural intertwiners into an automorphism pullback

Separation by a smooth additive character on the center, with self-extensions
allowed in the source category.
-/

open CategoryTheory

universe u v

namespace Langlands.SmoothRep

/-- A group automorphism moving a central element as detected by a smooth
additive character admits no nonzero natural intertwiner from the inclusion
of a full finite-length subcategory closed under self-extensions. -/
def CentralPullbackVanishingStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : ObjectProperty (SmoothRep.{0,u,v} ℂ G))
    (_ : ∀ X, P X → X.HasFiniteLength)
    (_ : ∀ X Y (j : X ⟶ Y) (q : Y ⟶ X), P X →
      IsShortExact (hom j) (hom q) → P Y)
    (e : G ≃ₜ* G) (z : G) (_ : z ∈ Subgroup.center G)
    (χ : G → ℂ) (_ : ∀ g h, χ (g * h) = χ g + χ h)
    (_ : IsOpen {g | χ g = 0}) (_ : χ (e z) ≠ χ z)
    (δ : P.ι ⟶ P.ι ⋙ pullbackFunctor e), δ = 0

end Langlands.SmoothRep
