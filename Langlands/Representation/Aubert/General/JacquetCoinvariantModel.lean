import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient
import Langlands.Representation.Induction.ClosedSemidirect
import Langlands.Representation.Jacquet.SmoothTwist

/-! # The common coinvariant model for normalized Jacquet representations -/

noncomputable section

namespace Langlands.Aubert.General

open ClosedSemidirect

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- The normalized Jacquet functor's localization by the trivial character
is the ordinary radical coinvariant representation with the inverse
half-modulus action. -/
def normalizedJacquetCoinvariantEquiv (U M : Subgroup G) (hU : IsClosed (U : Set G))
    (hMU : M ≤ Subgroup.normalizer U) (A : SmoothRep.{0, uG, uV} ℂ G) :
    Representation.Equiv ((normalizedJacquetFunctor U M hU hMU).obj A).representation
      (Jacquet.characterTwistedAction A.representation U M hMU
        (HaarModulus.closedInverseHalfCharacter U hU M hMU)) :=
  normalizedJacquetOrdinaryEquiv U M hU hMU A

/-- With the trivial character the normalization in the closed semidirect
triple gives the same coinvariant model for Jacquet restriction. -/
def normalizedLocalizationCoinvariantEquiv (T : Triple G) (χ : Character T) (hχ : χ.theta = 1)
    (A : SmoothRep.{0, uG, uV} ℂ G) :
    Representation.Equiv (χ.normalizedLocalizationFunctor.obj A).representation
      (Jacquet.characterTwistedAction A.representation T.U T.M T.normalizes T.inverseHalfModulus) := by
  obtain ⟨θ, hθ, hinv⟩ := χ
  change θ = 1 at hχ
  subst θ
  exact twistEquiv _ (Jacquet.Localization.trivialEquiv A.representation T.U T.M T.normalizes)

end Langlands.Aubert.General
