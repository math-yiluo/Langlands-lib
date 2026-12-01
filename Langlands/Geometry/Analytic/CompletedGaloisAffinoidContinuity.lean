import Langlands.Geometry.Analytic.CompletedGaloisAnalyticAction
import Langlands.Geometry.Analytic.GroundFieldExtensionAffinoidProbeContinuity

/-! # Affinoid continuity for the completed absolute Galois action -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompletedGaloisCoefficientAction
open Langlands.Analytic.PresentedAffinoidAlgebra.GroundFieldExtension (isometricAutomorphisms)
open Langlands.GaloisRepresentation.HodgeTate (Completed)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedObjectEquiv)

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

private def transportedCoefficientAction (N : NormedAlgebra F (Completed p F))
    (hN : N = completedNormedAlgebra p F) :
    letI := N
    Field.absoluteGaloisGroup F →* isometricAutomorphisms F (Completed p F) :=
  hN.symm ▸ galoisCoefficientAction p F

private theorem continuous_transportedCoefficientOrbit (N : NormedAlgebra F (Completed p F))
    (hN : N = completedNormedAlgebra p F) (t : Completed p F) :
    Continuous (fun σ : Field.absoluteGaloisGroup F =>
      (transportedCoefficientAction p F N hN σ).val t) := by
  subst N
  exact continuous_galoisCoefficientOrbit p F t

variable [IsUltrametricDist F] [CompleteSpace F]

private theorem completedFieldEmbedding_normedAlgebra :
    (completedFieldEmbedding p F).normedAlgebra = completedNormedAlgebra p F := by
  have hinj : Function.Injective
      (fun A : NormedAlgebra F (Completed p F) => A.toAlgebra) := by
    intro A B h
    cases A
    cases B
    cases h
    rfl
  exact hinj (Algebra.algebra_ext _ _ fun _ => rfl)

set_option maxHeartbeats 400000 in
/-- The actual absolute Galois action after completed scalar extension
satisfies the compact affinoid function tests. -/
theorem isContinuousSemilinearAction_completedGaloisAnalyticAction
    (X : (of F).CompatibleAnalyticCategory.{u, v}) :
    IsContinuousSemilinearAction (completedGaloisAnalyticAction p F X) := by
  obtain ⟨A, rfl⟩ := localizedObjectEquiv.surjective X
  unfold completedGaloisAnalyticAction
  exact isContinuousSemilinearAction_coefficientAnalyticAction
    (completedFieldEmbedding p F) A _
    (continuous_transportedCoefficientOrbit p F _
      (completedFieldEmbedding_normedAlgebra p F))

end Langlands.Analytic.SpaceOverField
