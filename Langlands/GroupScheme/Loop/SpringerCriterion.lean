import Langlands.GroupScheme.Loop.Springer
import Langlands.GroupScheme.Loop.CosetMap

/-! # The integral orbit criterion for the section locus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} (D : SpringerDatum G)

/-- The inverse translate of the reference section extends to the disc. -/
def IntegralOrbit (g : (loop G).obj A) : Prop :=
  ∃ y : discSpec A ⟶ D.V,
    puncture A ≫ y = (g⁻¹ : puncturedSpec A ⟶ G.X) • (toUnit _ ≫ D.gamma)

/-- Membership of a loop class is equivalent to integrality of the inverse translate. -/
def LoopCriterionStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] (D : SpringerDatum G)
    {A : CommAlgCat.{u} k} (g : (loop G).obj A),
    ofCoset G A (QuotientGroup.mk g) ∈ D.fibre.obj A ↔ D.IntegralOrbit g

/-- For a separated target there is at most one section with the prescribed frame value. -/
def SectionUniquenessStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    (D : SpringerDatum G) [IsSeparated D.V.hom] {A : CommAlgCat.{u} k} (x : Framed G A),
    Subsingleton (D.Sections x)

def CriterionStatement : Prop :=
  LoopCriterionStatement.{u} ∧ SectionUniquenessStatement.{u}

end Langlands.GroupScheme.Loop.SpringerDatum
