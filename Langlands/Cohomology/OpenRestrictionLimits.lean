import Langlands.Cohomology.OpenDerivedEvaluation
import Langlands.Topology.ConstantModuleSheafLimits

/-! # Limits on open subspaces -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace Langlands.Cohomology.OpenDerivedEvaluation

variable {X : TopCat.{u}} (U : Opens X) (R : Type u) [CommRing R]

instance restrict_preservesLimitsOfShape {I : Type u} [Category.{u} I] :
    PreservesLimitsOfShape I (restrict U R) := by
  have : (restrict U R).IsRightAdjoint := (extensionByZeroAdjunction U R).isRightAdjoint
  infer_instance

/-- If the stages restrict to constant sheaves on a connected, locally connected open,
the restriction of their inverse limit is the constant sheaf of the limit of their
sections on the open. -/
def restrictLimitConstantIso [ConnectedSpace U] [LocallyConnectedSpace U]
    {I : Type u} [Category.{u} I] (T : I ⥤ X.Sheaf (ModuleCat.{u} R))
    (hT : ∀ i, Sheaf.IsConstant (Opens.grothendieckTopology U) ((restrict U R).obj (T.obj i))) :
    (restrict U R).obj (limit T) ≅
      (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{u} R)).obj
        (limit (T ⋙ restrict U R ⋙ (sheafSections (Opens.grothendieckTopology U)
          (ModuleCat.{u} R)).obj (op (⊤ : Opens U)))) :=
  preservesLimitIso (restrict U R) T ≪≫
    TopCat.limitOfConstantModuleSheavesIso (TopCat.of U) R (T ⋙ restrict U R) hT

end Langlands.Cohomology.OpenDerivedEvaluation
