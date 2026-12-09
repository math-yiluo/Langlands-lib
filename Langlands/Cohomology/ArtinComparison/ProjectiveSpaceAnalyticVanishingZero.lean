import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotientZero
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteness
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwisting
import Langlands.Cohomology.TopologicalDiscreteCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness

/-! # Analytic cohomology and stalk generation on zero-dimensional projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

local notation "P₀" => complexProjectiveSpace 0 complexBasePoint

/-- Every holomorphic module on the zero-dimensional complex projective space
has zero cohomology in positive degrees. -/
def ProjectiveSpaceAnalyticVanishingZeroStatement : Prop :=
  ∀ (q : ℕ) (F : SheafOfModules (complexHolomorphicRings P₀)),
    IsZero ((complexAnalyticModuleCohomology P₀ (q + 1)).obj F)

set_option backward.isDefEq.respectTransparency false in
/-- The projective space of dimension zero has one complex point, so all of its
higher module sheaf cohomology vanishes. -/
theorem projectiveSpaceAnalyticVanishingZero : ProjectiveSpaceAnalyticVanishingZeroStatement := by
  intro q F
  let e : P₀ ≅ complexBasePoint :=
    Over.isoMk (asIso (projectiveSpaceOver 0 complexBasePoint.left ↘ complexBasePoint.left))
      (by simp [complexProjectiveSpace])
  let E : (complexPoints P₀ : Type) ≅ (complexPoints complexBasePoint : Type) :=
    (schemePointTopCatFunctor ℂ ℂ ⋙ forget TopCat).mapIso e
  let : Subsingleton (complexPoints P₀) :=
    ⟨fun x y => E.toEquiv.injective (Subsingleton.elim _ _)⟩
  exact isZero_ordinaryCohomology_succ_of_discrete (complexPoints P₀) ℂ
    ((complexAnalyticModuleToComplexSheaf P₀).obj F) q

set_option backward.isDefEq.respectTransparency false in
/-- A finite-type holomorphic module on the point is generated at its stalk in degree zero. -/
theorem projectiveSpaceAnalyticTwistStalkGeneration_zero
    (F : SheafOfModules (complexHolomorphicRings P₀)) (hF : F.IsFiniteType)
    (x : complexPoints P₀) :
    ∃ (r : ℕ) (p : SheafOfModules.free (R := complexHolomorphicRings P₀) (Fin r) ⟶
      (complexProjectiveAnalyticTwist 0 0).obj F),
      Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings P₀) x p).hom := by
  obtain ⟨r, p, hp⟩ := projectiveSpaceAnalyticCoherentQuotientZero F hF
  let : (Opens.map (complexPointToScheme P₀)).IsContinuous
      (Opens.grothendieckTopology (P₀).left.toTopCat)
      (Opens.grothendieckTopology (complexPoints P₀)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (complexPointToScheme P₀))
      (coverPreserving_opens_map (complexPointToScheme P₀))
  let e := SheafOfModules.pullbackObjFreeIso (F := Opens.map (complexPointToScheme P₀))
    (J := Opens.grothendieckTopology (P₀).left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints P₀))
    (complexAnalytificationRingMap P₀) (Fin r)
  let g := e.inv ≫ p ≫ (complexProjectiveAnalyticTwistZeroIso 0 F).inv
  exact ⟨r, g, (SheafOfModules.epi_iff_surjective_stalkMap g).mp inferInstance x⟩

end Langlands.Cohomology.ArtinComparison
