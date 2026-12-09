import Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected
import Langlands.Cohomology.ArtinComparison.HolomorphicStructureCoherence
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceHolomorphicStructureCoherent

/-! # Oka coherence on complex projective space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.ArtinComparison

/-- The holomorphic structure sheaf of complex projective space is coherent. -/
theorem projectiveSpaceHolomorphicStructureCoherent :
    ProjectiveSpaceHolomorphicStructureCoherentStatement := by
  intro n
  let f : projectiveSpaceAtUniverse.{0} n ⟶ Spec (.of (ULift.{0} ℤ)) :=
    Langlands.AlgebraicGeometry.projectiveSpaceToSpec (ULift.{0} ℤ) n
  let : IsIso (terminal.from (Spec (.of (ULift.{0} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  let : SmoothOfRelativeDimension n f :=
    Langlands.AlgebraicGeometry.ProjectiveSpace.smoothOfRelativeDimension_projectiveSpaceToSpec
      (ULift.{0} ℤ) n
  have hf : Smooth f :=
    SmoothOfRelativeDimension.smooth (n := n) (f := f)
  have hterminal : Smooth (terminal.from (projectiveSpaceAtUniverse.{0} n)) := by
    rw [← terminalIsTerminal.hom_ext
      (f ≫ terminal.from (Spec (.of (ULift.{0} ℤ))))
      (terminal.from (projectiveSpaceAtUniverse.{0} n))]
    exact MorphismProperty.comp_mem @Smooth _ _ hf inferInstance
  let : Smooth (complexProjectiveSpace n complexBasePoint).hom := by
    change Smooth ((projectiveSpaceOver n (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact smooth_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (terminal.from (Spec (.of ℂ)))
        (terminal.from (projectiveSpaceAtUniverse.{0} n))).flip hterminal
  exact isCoherent_complexHolomorphicStructure_of_smooth

end Langlands.Cohomology.ArtinComparison
