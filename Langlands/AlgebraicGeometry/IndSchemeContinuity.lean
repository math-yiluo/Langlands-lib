import Langlands.AlgebraicGeometry.IndSchemeTopology

/-! # Functoriality of the final Zariski topology on field points -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

/-- Every natural transformation acts continuously on field points, and two
presentations of the same functor give the same topology. -/
def GeometricContinuityStatement : Prop :=
  ∀ {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F),
    (∀ {G : CommAlgCat.{u} K ⥤ Type v} (Q : IndSchemePresentation (k := CommRingCat.of K) G)
      (α : F ⟶ G), @Continuous _ _ P.geometricTopology Q.geometricTopology
        (α.app (CommAlgCat.of K K))) ∧
    (∀ P' : IndSchemePresentation (k := CommRingCat.of K) F,
      P.geometricTopology = P'.geometricTopology)

end Langlands.IndSchemePresentation
