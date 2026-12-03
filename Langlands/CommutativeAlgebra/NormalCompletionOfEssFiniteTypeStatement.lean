import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.EssentialFiniteness
import StacksFrontier.RingTheory.IntegrallyClosed.Defs

/-! # Analytic normality over a complete Noetherian local base -/

universe u

namespace Langlands.CommutativeAlgebra

/-- The maximal-ideal completion of a normal local algebra essentially of finite type over a
complete Noetherian local ring is normal. -/
def NormalCompletionOfEssFiniteTypeStatement : Prop :=
  ∀ (R A : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [Algebra.EssFiniteType R A], IsNormalRing A →
      IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A)

end Langlands.CommutativeAlgebra
