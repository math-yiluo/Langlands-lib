import Langlands.Cohomology.ArtinComparison.InverseImage
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Geometry.EtaleDerivedSections
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # Sections and higher direct images for the classical morphism of sites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The largest open is terminal in the site of local homeomorphisms. -/
def opensTopIsTerminal (T : TopCat.{u}) :
    IsTerminal ((TopCat.LocalHomeomorphOver.opensInclusion T).obj (⊤ : Opens T)) := by
  refine IsTerminal.ofUniqueHom (fun U => MorphismProperty.Over.homMk
    (TopCat.ofHom ⟨fun y => (⟨U.hom y, trivial⟩ : (⊤ : Opens T)),
      U.hom.hom.continuous.subtype_mk _⟩) (by ext y; rfl)) ?_
  intro U f
  apply MorphismProperty.Over.Hom.ext
  ext y
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (MorphismProperty.Over.w f) y

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

instance directImage_preservesFiniteLimits : PreservesFiniteLimits (directImage X R) :=
  inferInstance

instance directImage_additive : (directImage X R).Additive :=
  Functor.additive_of_preserves_binary_products (directImage X R)

/-- The higher direct image functors of the classical morphism of sites. -/
def higherDirectImage (q : ℕ) :
    TopologicalDerivedSections.ModuleSheaf (complexPoints X) R ⥤ ModuleSheaf X.left R :=
  (directImage X R).rightDerived q

/-- In degree zero the higher direct image recovers the classical direct image. -/
def higherDirectImageZeroIso : higherDirectImage X R 0 ≅ directImage X R :=
  (directImage X R).rightDerivedZeroIsoSelf

/-- The classical site functor identifies the terminal objects of the two sites. -/
def terminalObjectIso :
    (TopCat.LocalHomeomorphOver.opensInclusion (complexPoints X)).obj ⊤ ≅
      (classicalSiteMap X).obj (⊤_ X.left.Etale) :=
  (opensTopIsTerminal (complexPoints X)).uniqueUpToIso
    (isLimitOfHasTerminalOfPreservesLimit (classicalSiteMap X))

private def terminalSectionsIso :
    directImage X R ⋙
        (sheafSections X.left.smallEtaleTopology (ModuleCat.{0} R)).obj (op (⊤_ X.left.Etale)) ≅
      Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R) := by
  let E := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) (ModuleCat.{0} R)
  let Γ := (sheafSections (TopCat.LocalHomeomorphOver.topology (complexPoints X))
    (ModuleCat.{0} R))
  let Γord := Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R)
  let e : Γ.obj (op ((TopCat.LocalHomeomorphOver.opensInclusion (complexPoints X)).obj ⊤)) ≅
      E.inverse ⋙ Γord := NatIso.ofComponents (fun S => Iso.refl _) (by intros; rfl)
  exact Functor.isoWhiskerLeft E.functor (Γ.mapIso (terminalObjectIso X).op ≪≫ e) ≪≫
    (Functor.associator E.functor E.inverse Γord).symm ≪≫
    Functor.isoWhiskerRight E.unitIso.symm Γord ≪≫ Functor.leftUnitor Γord

/-- Ordinary global sections of a classical sheaf agree with étale global sections of its
classical direct image. -/
def directImageSectionsIso :
    directImage X R ⋙ sections X.left R ≅
      Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R) :=
  Functor.isoWhiskerLeft (directImage X R) (sectionsIso X.left R) ≪≫
    terminalSectionsIso X R

end Langlands.Cohomology.ArtinComparison
