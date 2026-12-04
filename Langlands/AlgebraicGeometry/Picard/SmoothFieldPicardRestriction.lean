import Langlands.AbelianScheme.PicardOpenSubgroup
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.StructuralAtlasSchemeCompatibilityProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChange
import Langlands.AlgebraicGeometry.AlgebraicSpace.AtlasIsoTransport
import Langlands.AlgebraicGeometry.AlgebraicSpace.RelativeHelpers

/-! # Smooth Picard scheme representatives of field restrictions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

open AlgebraicSpace

/-- Every field restriction of the Picard sheaf of a proper family with a smooth étale
atlas has a smooth representing scheme. -/
theorem smoothFieldPicardRestriction {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {U : Over S} (a : (schemeYoneda S).obj U ⟶ (picardFunctor f).obj)
    (ha : IsEtale a) (hs : IsSurjective a) [Smooth U.hom]
    (K : Type u) [Field K] (t : Spec (.of K) ⟶ S) :
    ∃ Q : Over (Spec (.of K)), Smooth Q.hom ∧
      Nonempty (((restrictPresheaf t).obj (picardFunctor f).obj).RepresentableBy Q) := by
  let g := pullback.snd f t
  obtain ⟨Q, _, _, ⟨r⟩⟩ := fieldPicardFunctorRepresentability K _ g
    (inferInstanceAs (IsProper (pullback.snd f t)))
  let e := picardFunctorIsoOfIsPullback (IsPullback.of_hasPullback f t)
  let r' := r.ofIso e.symm
  let e' := Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _ r'
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have he : IsEtale (restrictAtlas t a) := relative_restrictAtlas (@Etale.{u}) ha
  have hp : IsSurjective (restrictAtlas t a) := relative_restrictAtlas (@Surjective.{u}) hs
  obtain ⟨b, hbE, hbS⟩ := exists_etale_surjective_of_represented_atlas
    (restrictAtlas t a ≫ e'.inv) (he.comp_iso e'.symm) (hp.comp_iso e'.symm)
  have hSmooth : Smooth (((Over.pullback t).obj U).hom) :=
    inferInstanceAs (Smooth (pullback.snd U.hom t))
  refine ⟨Q, smoothEtaleSourceDescent _ _ _ b.left Q.hom hbE hbS ?_, ⟨r'⟩⟩
  rwa [Over.w b]

end Langlands.AlgebraicGeometry.Picard
