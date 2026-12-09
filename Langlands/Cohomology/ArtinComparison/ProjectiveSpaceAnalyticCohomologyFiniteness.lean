import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Sheaf.RestrictScalarsSheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent

/-! # Cartan–Serre finiteness in degree one on complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

/-- Regard a holomorphic module as a sheaf of complex vector spaces. A complex number acts
on sections by the corresponding constant holomorphic function. -/
def complexAnalyticModuleToComplexSheaf (Y : Over (Spec (.of ℂ))) :
    SheafOfModules.{0} (complexHolomorphicRings Y) ⥤ ModuleSheaf (complexPoints Y) ℂ :=
  SheafOfModules.forgetToSheafModuleCat (complexHolomorphicRings Y)
      (op (⊤ : Opens (complexPoints Y))) isTerminalTop.op ⋙
    Langlands.Sheaf.RestrictScalarsSheaf.functor (L := complexHolomorphicSections Y ⊤)
      (algebraMap ℂ (complexHolomorphicSections Y ⊤))

/-- Ordinary sheaf cohomology of a holomorphic module, with its complex scalar action. -/
def complexAnalyticModuleCohomology (Y : Over (Spec (.of ℂ))) (q : ℕ) :
    SheafOfModules.{0} (complexHolomorphicRings Y) ⥤ ModuleCat.{0} ℂ :=
  complexAnalyticModuleToComplexSheaf Y ⋙ ordinaryCohomology (complexPoints Y) ℂ q

/-- Degree-one Cartan–Serre finiteness on complex projective space. -/
def ProjectiveSpaceAnalyticCohomologyFinitenessStatement : Prop :=
  ∀ (n : ℕ)
    (F : SheafOfModules.{0} (complexHolomorphicRings (complexProjectiveSpace n complexBasePoint))),
    F.IsCoherent →
      Module.Finite ℂ ((complexAnalyticModuleCohomology
        (complexProjectiveSpace n complexBasePoint) 1).obj F : Type)

end Langlands.Cohomology.ArtinComparison
