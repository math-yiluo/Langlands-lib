import Langlands.Cohomology.ArtinComparison.ComplexAnalyticOpenScalars
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicChartGerms
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Sheaf.RestrictScalarsSheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent

/-!
# Cartan's Theorem B on regular complex chart opens

An open set `U` of the complex points of a scheme over `ℂ` that lies in the source of a regular
point chart is a complex manifold, and the chart coordinates are holomorphic functions on `U`
that separate points and give local coordinates everywhere. If `U` is moreover holomorphically
convex, it is a Stein manifold, and Cartan's Theorem B (Séminaire Henri Cartan 1951–1952,
exposé 18, §4) asserts that every coherent analytic sheaf on `U` has vanishing cohomology in
all positive degrees. This file states that vanishing as `ComplexChartCartanTheoremBStatement`
and does not prove it.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

/-- The holomorphic hull of a set `K` of points of an analytic open `U`: the points `x` of `U`
such that every bound `‖f y‖ ≤ b` for a scalar holomorphic function `f` on `U` holding on `K`
also holds at `x`. For compact `K` this is Cartan's H-envelope `|f(x)| ≤ sup_K |f|`. -/
def complexHolomorphicHull {Y : Over (Spec (.of ℂ))}
    (U : Opens (complexPoints Y)) (K : Set U) : Set U :=
  {x | ∀ (f : complexHolomorphicSections Y U) (b : ℝ),
    (∀ y ∈ K, ‖f.1 y‖ ≤ b) → ‖f.1 x‖ ≤ b}

/-- Holomorphic convexity of an analytic open: the holomorphic hull of every compact subset is
compact (Cartan's condition (α)). -/
def IsComplexHolomorphicallyConvex {Y : Over (Spec (.of ℂ))}
    (U : Opens (complexPoints Y)) : Prop :=
  ∀ K : Set U, IsCompact K → IsCompact (complexHolomorphicHull U K)

/-- **Cartan's Theorem B** for a holomorphically convex open `U` contained in the source of a
regular complex point chart: every coherent module over the holomorphic ring sheaf of `U` has
zero ordinary sheaf cohomology over `ℂ` in every positive degree. -/
def ComplexChartCartanTheoremBStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) (d : ℕ) (c : PointChart Y d)
    (U : Opens (complexPoints Y)), (U : Set (complexPoints Y)) ⊆ (complexPointChart c).source →
    IsComplexHolomorphicallyConvex U →
    ∀ (F : SheafOfModules.{0} (complexHolomorphicRingsOn Y U)), Stacks.SheafOfModules.IsCoherent F →
      ∀ q : ℕ, IsZero ((complexAnalyticModuleOnToComplexSheaf Y U ⋙
        ordinaryCohomology (TopCat.of U) ℂ (q + 1)).obj F)

end Langlands.Cohomology.ArtinComparison
