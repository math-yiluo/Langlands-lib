import Langlands.Cohomology.ArtinComparison.ConstantEffacement
import Langlands.Cohomology.TopologicalDiscreteCohomology
import Langlands.AlgebraicGeometry.PointTopology.SchemeTopologyExistenceProofs

/-! # Local effacement over zero-dimensional smooth complex schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Y : Over (Spec (.of ℂ))) [LocallyOfFiniteType Y.hom] (R : Type) [CommRing R]

/-- The local effacement conclusion for a scheme with a discrete complex point space. -/
theorem constantLocalEffacementAt_discrete [DiscreteTopology (complexPoints Y)]
    (M : ModuleCat.{0} R) (q : ℕ) (y : complexPoints Y) :
    ConstantLocalEffacementAt Y R M q y := by
  intro a
  let C := (constantSheaf (Opens.grothendieckTopology (complexPoints Y)) (ModuleCat.{0} R)).obj M
  have h := (TopologicalDerivedSections.isZero_ordinaryCohomology_succ_of_discrete
    (complexPoints Y) R C q).of_iso ((cohomologyOnIdentityEtaleObjectIso Y R (q + 1)).app C)
  have := ModuleCat.isZero_iff_subsingleton.mp h
  have ha : a = 0 := Subsingleton.elim _ _
  refine ⟨identityEtaleObject Y.left, 𝟙 _, Over.homMk y.left (Category.comp_id _), ?_⟩
  rw [ha, map_zero]

section DimensionZero

variable (X : Over (Spec (.of ℂ))) [SmoothOfRelativeDimension 0 X.hom]

/-- A smooth complex scheme of relative dimension zero has discrete complex points. -/
theorem discreteTopology_complexPoints_of_smoothOfRelativeDimension_zero :
    DiscreteTopology (complexPoints X) := by
  let B : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have : Subsingleton (complexPoints B) :=
    ⟨fun p q => (Over.mkIdTerminal (X := Spec (.of ℂ))).hom_ext p q⟩
  let U : B.left.Etale := MorphismProperty.Over.mk ⊤ X.hom
    ((Etale.iff_smoothOfRelativeDimension_zero X.hom).mpr inferInstance)
  let X' := ((complexEtaleOver B).obj U).left
  let e : X' ≅ X := Over.isoMk (Iso.refl _) (by
    change 𝟙 X.left ≫ X.hom = X.hom ≫ 𝟙 _
    simp)
  have h : IsLocalHomeomorph ((classicalSiteMap B).obj U).hom :=
    ((classicalSiteMap B).obj U).prop
  have : DiscreteTopology
      ((Functor.fromPUnit (complexPoints B)).obj ((classicalSiteMap B).obj U).right) :=
    inferInstanceAs (DiscreteTopology (complexPoints B))
  have hd : DiscreteTopology (complexPoints X') := h.comap_discreteTopology
  let φ := (Langlands.AlgebraicGeometry.PointTopology.schemePointTopCatFunctor ℂ ℂ).mapIso e
  exact (TopCat.homeoOfIso φ).symm.isEmbedding.discreteTopology

/-- Constant-coefficient local effacement holds in relative dimension zero. -/
theorem constantLocalEffacementAt_of_smoothOfRelativeDimension_zero
    (M : ModuleCat.{0} R) (q : ℕ) (y : complexPoints X) :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 0) (f := X.hom)
    ConstantLocalEffacementAt X R M q y := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 0) (f := X.hom)
  have := discreteTopology_complexPoints_of_smoothOfRelativeDimension_zero X
  exact constantLocalEffacementAt_discrete X R M q y

end DimensionZero

end Langlands.Cohomology.ArtinComparison
