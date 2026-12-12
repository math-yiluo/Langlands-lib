import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.ConstituentRelations

/-! # Casselman's strict inequalities at the ends of inducing data -/

namespace Langlands.AllFieldBZ.Classification

open Langlands.Classification (HasScalarCharacter IsIrreducibleSubrepresentation)
open Langlands.LocalFactor.LocalAbelian (uniformizerUnit)

universe uF uV

/-- An irreducible smooth representation is essentially square-integrable exactly
when in every proper normalized induction of irreducibles containing it as a
subrepresentation, the first block has strictly greater real exponent than the last.
The logarithm of the central norm at a uniformizer reverses the exponent order. -/
def InductionEndpointCriterionStatement (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  ∀ (n : ℕ), 0 < n →
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier), π.IsIrreducible →
      (JacquetLanglands.IsEssentiallySquareIntegrable π.representation ↔
        ∀ (B : GeneralLinear.BlockShape n)
          (σ : ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier))
          (ω : Fin B.length → F.Carrierˣ →* ℂˣ),
          (∀ i, (σ i).IsIrreducible) →
          (∀ i, HasScalarCharacter (σ i).representation GeneralLinear.scalar (ω i)) →
          IsIrreducibleSubrepresentation
            ((T.normalizedProductInductionFunctor B).obj σ).representation π.representation →
          ∀ i j : Fin B.length, i.val = 0 → j.val + 1 = B.length → i < j →
            Real.log ‖(ω i (uniformizerUnit T) : ℂ)‖ / B.size i <
              Real.log ‖(ω j (uniformizerUnit T) : ℂ)‖ / B.size j)

end Langlands.AllFieldBZ.Classification
