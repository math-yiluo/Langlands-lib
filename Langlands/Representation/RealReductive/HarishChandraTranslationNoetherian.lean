import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.TensoringCenterImage

/-! # The ascending chain condition for Harish-Chandra translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

open Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The order embedding from jointly stable subspaces to enveloping-algebra submodules. -/
def stableLatticeEnvelopingEmbedding (X : GKModule.{u, v, w} R) :
    letI := representationModule X.lieAction
    X.StableLattice ↪o Submodule (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space := by
  letI := representationModule X.lieAction
  exact {
    toFun := fun S => representationSubmodule X.lieAction S.val S.prop.2
    inj' := by
      intro S T h
      apply Subtype.ext
      ext x
      exact Iff.of_eq (congrArg
        (fun U : Submodule (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space => x ∈ U) h)
    map_rel_iff' := Iff.rfl }

/-- Finite generation over the enveloping algebra gives the ascending chain condition on
jointly stable subspaces. -/
theorem wellFoundedGT_of_isFinitelyGenerated (X : GKModule.{u, v, w} R)
    (hX : X.IsFinitelyGenerated) : WellFoundedGT X.StableLattice := by
  let _ := representationModule X.lieAction
  let _ : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :=
    envelopingNoetherian ℂ R.complexLieAlgebra
  let _ : Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space := hX
  exact X.stableLatticeEnvelopingEmbedding.strictMono.wellFoundedGT

/-- Translation by a finite-dimensional factor preserves finite generation over the enveloping
algebra. -/
theorem isFinitelyGenerated_translation (X : GKModule.{u, v, w} R)
    (F : GKModule.{u, v, w'} R) [FiniteDimensional ℂ F.Space]
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) (hX : X.IsFinitelyGenerated) :
    (X.translation F χ hR).IsFinitelyGenerated := by
  have hTensor : (X.tensor F).IsFinitelyGenerated :=
    moduleFinite_tensorLieAction X.lieAction F.lieAction hX
  exact isFinitelyGenerated_of_injective
    (generalizedEigenspace (X.tensor F).lieAction χ).subtype
    (fun _ _ => rfl) Subtype.val_injective hTensor

end Langlands.RealReductive.GKModule
