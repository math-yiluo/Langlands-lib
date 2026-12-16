import Langlands.GroupScheme.SectionOrbitStabilizer
import Langlands.GroupScheme.StabilizerDescent
import Langlands.GroupScheme.SchematicGroupIdentities

/-! # Comparing a stabilizer family with its restriction to a section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z)

/-- Compare pulling the section group back to `R` with taking the stabilizer
directly at the section evaluated on the invariant of `i`. -/
def sectionFibreIso :
    (baseChange (i ≫ χ).left).obj (fibreGroup b ε) ≅ fibreGroup b (i ≫ χ ≫ ε) :=
  Descent.pullbackComparison ε.left (i ≫ χ).left (i ≫ χ ≫ ε).left
    (by simp only [Over.comp_left, Category.assoc]) (stabilizerGroup b)

/-- After the canonical comparison of pullbacks, the isomorphism is
conjugation by every transporter from the section to `i`. -/
def IsSectionTransport
    (e : (baseChange (i ≫ χ).left).obj (fibreGroup b ε) ≅ fibreGroup b i) : Prop :=
  IsCanonicalTransport b (i ≫ χ ≫ ε) i ((sectionFibreIso b χ ε i).symm ≪≫ e)

/-- Compare the group over a section with the universal stabilizer on a
smooth locus covered by translates of the section. Commutativity on the
section need only be verified after a schematically dominant base change. -/
def SectionStabilizerComparisonStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S}
    [IsSeparated Z.hom] [IsSeparated G.X.hom]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) [Smooth i.left]
    (p : G.X ⊗ C ⟶ R) [Smooth p.left] [Surjective p.left] [QuasiCompact p.left],
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → p ≫ i = sectionOrbit b ε →
    ∀ {D : Scheme.{u}} (j : D ⟶ C.left) [IsSchemeTheoreticallyDominant j] [QuasiCompact j],
      IsCommMonObj ((baseChange j).obj (fibreGroup b ε)).X →
      Smooth (fibreGroup b ε).X.hom ∧ IsCommMonObj (fibreGroup b ε).X ∧
      Smooth (fibreGroup b i).X.hom ∧ IsCommMonObj (fibreGroup b i).X ∧
      ∃! e : (baseChange (i ≫ χ).left).obj (fibreGroup b ε) ≅ fibreGroup b i,
        IsSectionTransport b χ ε i e

end Langlands.GroupScheme.ActionStabilizer
