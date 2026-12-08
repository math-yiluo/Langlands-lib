import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparison

/-! # Global sections of analytified coherent sheaves on projective complex schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.Cohomology.ArtinComparison

/-- On a reduced projective complex scheme, the analytification unit of a coherent sheaf is
bijective on global sections. -/
def ProjectiveCoherentGlobalSectionsStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left], IsProjectiveMorphism X.hom →
    ∀ G : X.left.Modules, G.IsCoherent →
      Function.Bijective (((complexModuleAnalytificationAdjunction X).unit.app G).val.app (op ⊤))

instance isReduced_complexBasePoint : IsReduced complexBasePoint.left :=
  inferInstanceAs (IsReduced (Spec (.of ℂ)))

instance locallyOfFiniteType_complexBasePoint : LocallyOfFiniteType complexBasePoint.hom :=
  inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))

theorem projectiveCoherentGlobalSections_of_directImageComparison
    (h : ProjectiveModuleDirectImageComparisonStatement) :
    ProjectiveCoherentGlobalSectionsStatement := by
  intro X _ hX G hG
  have : IsProper X.hom := isProper_of_isProjectiveMorphism _ hX
  let f : X ⟶ complexBasePoint := Over.homMk X.hom (by simp)
  have hc : IsIso ((complexModuleDirectImageComparison f).app G) := h X complexBasePoint f hX G hG
  let adjX := complexModuleAnalytificationAdjunction X
  let adjY := complexModuleAnalytificationAdjunction complexBasePoint
  have hmate : IsIso (mateEquiv adjX adjY (complexModuleDirectImageComparison f)) := by
    unfold complexModuleDirectImageComparison
    rw [Equiv.apply_symm_apply]
    infer_instance
  have key := unit_mateEquiv adjX adjY (complexModuleDirectImageComparison f) G
  simp only [Functor.id_obj] at key
  have hrhs : IsIso (adjY.unit.app ((Scheme.Modules.pushforward f.left).obj G) ≫
      (complexModuleAnalytificationRightAdjoint complexBasePoint).map
        ((complexModuleDirectImageComparison f).app G)) := inferInstance
  rw [← key] at hrhs
  have hpush : IsIso ((Scheme.Modules.pushforward f.left).map (adjX.unit.app G)) :=
    IsIso.of_isIso_comp_right _
      ((mateEquiv adjX adjY (complexModuleDirectImageComparison f)).app _)
  exact ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pushforward f.left).map (adjX.unit.app G)).app ⊤)

end Langlands.Cohomology.ArtinComparison
