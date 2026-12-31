import Langlands.Ngo.Hitchin.BunSchemeDiagonal
import Langlands.Ngo.Hitchin.BunDiagonal.UniversalSection
import Langlands.AlgebraicGeometry.Picard.LineHom.AffineExtension
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationProperties

/-! # Representability of the diagonal for bundles on a proper smooth curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin
namespace BunDiagonal

variable {k : Type u} [Field k] (X T : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  (Y : Over (curve X T).left) [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom]

/-- Descent extends the universal property on affine tests to all tests. -/
theorem affine_base [IsAffine T.left] :
    ∃ I : Over T.left, Nonempty ((schemeYoneda T.left).obj I ≅ base (curve X T) Y) ∧
      IsAffineHom I.hom ∧ LocallyOfFinitePresentation I.hom := by
  obtain ⟨I, t, ha, hf, ht⟩ := universal_section X T Y
  let f : (schemeYoneda T.left).obj I ⟶ base (curve X T) Y :=
    uliftYonedaEquiv.{u + 1}.symm ((parameterEquiv (curve X T) Y I).symm t)
  have : IsIso f := by
    refine Picard.LineHom.isIso_of_bijective_affine ((schemeSheaf T.left).obj I).property
      (baseSheaf (curve X T) Y).property f ?_
    intro S hS
    exact (parameterEquiv (curve X T) Y S).symm.bijective.comp
      ((ht S hS).comp Equiv.ulift.bijective)
  exact ⟨I, ⟨asIso f⟩, ha, hf⟩

private lemma local_base {U : Scheme.{u}} [IsAffine U] (b : U ⟶ T.left) :
    ∃ I : Over U, Nonempty ((schemeYoneda U).obj I ≅ (Over.map b).op ⋙ base (curve X T) Y) ∧
      IsAffineHom I.hom ∧ LocallyOfFinitePresentation I.hom := by
  let T' : Over (Spec (.of k)) := Over.mk (b ≫ T.hom)
  have : IsAffine T'.left := ‹IsAffine U›
  obtain ⟨q, hq⟩ : ∃ q : (curve X T').left ⟶ (curve X T).left,
      IsPullback q (curve X T').hom (curve X T).hom b :=
    ⟨_, IsPullback.of_right' (IsPullback.of_hasPullback (b ≫ T.hom) X.hom).flip
      (IsPullback.of_hasPullback T.hom X.hom).flip⟩
  let Y' := (Over.pullback q).obj Y
  have : IsAffineHom Y'.hom := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback Y.hom q) ‹IsAffineHom Y.hom›
  have : LocallyOfFinitePresentation Y'.hom :=
    locallyOfFinitePresentation_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback Y.hom q) ‹LocallyOfFinitePresentation Y.hom›
  obtain ⟨I, ⟨e⟩, ha, hf⟩ := affine_base X T' Y'
  exact ⟨I, ⟨e ≪≫ (sectionBaseChangeIso (X := curve X T) (X' := curve X T') hq Y).symm⟩, ha, hf⟩

/-- Sections of an affine locally finitely presented scheme on the product family
are represented by an affine locally finitely presented scheme over the parameter. -/
theorem sections_representable :
    ∃ I : Over T.left, Nonempty ((schemeYoneda T.left).obj I ≅ base (curve X T) Y) ∧
      IsAffineHom I.hom ∧ LocallyOfFinitePresentation I.hom := by
  let W := T.left.affineCover
  choose I e ha hf using fun i => local_base X T Y (W.f i)
  exact LocalRepresentation.exists_affine_representation (baseSheaf (curve X T) Y).property
    W I (fun i => (e i).some) ha hf

end BunDiagonal

/-- The isomorphism presheaf of two bundles on the curve is a scheme locally
of finite presentation over their common parameter scheme. -/
theorem bunSchemeDiagonal : BunSchemeDiagonalStatement.{u} := by
  intro k _ X _ _ G _ _ T x y
  obtain ⟨Y, ha, hf, ⟨e⟩⟩ := BunDiagonal.diagonal_as_sections X T G x y
  obtain ⟨I, ⟨d⟩, _, hI⟩ := BunDiagonal.sections_representable X T Y
  exact ⟨I, ⟨d ≪≫ e⟩, hI⟩

end Langlands.Ngo.Hitchin
