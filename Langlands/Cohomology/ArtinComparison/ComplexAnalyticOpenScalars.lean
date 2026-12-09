import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Sheaf.RestrictScalarsSheaf

/-! # Complex scalars of holomorphic modules on analytic opens -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

/-- The scalar holomorphic ring sheaf restricted to the topological space of an analytic open. -/
abbrev complexHolomorphicRingsOn (Y : Over (Spec (.of ℂ)))
    (U : Opens (complexPoints Y)) : (TopCat.of U).Sheaf RingCat :=
  U.sheafRestrict.obj (complexHolomorphicRings Y)

/-- On an analytic open `U`, regard a holomorphic module as a sheaf of complex vector spaces.
The sections over each open are first modules over the holomorphic functions on `U`, through
restriction of functions, and a complex number then acts by the corresponding constant
function. -/
def complexAnalyticModuleOnToComplexSheaf (Y : Over (Spec (.of ℂ)))
    (U : Opens (complexPoints Y)) :
    SheafOfModules.{0} (complexHolomorphicRingsOn Y U) ⥤ ModuleSheaf (TopCat.of U) ℂ :=
  let W := (U.isOpenEmbedding.functor).obj (⊤ : Opens U)
  SheafOfModules.forgetToSheafModuleCat (complexHolomorphicRingsOn Y U)
      (op (⊤ : Opens U)) isTerminalTop.op ⋙
    Langlands.Sheaf.RestrictScalarsSheaf.functor (L := complexHolomorphicSections Y W)
      (algebraMap ℂ (complexHolomorphicSections Y W))

end Langlands.Cohomology.ArtinComparison
