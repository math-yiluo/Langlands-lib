import Langlands.Geometry.Analytic.GroundFieldExtensionEquivariantFunctor
import Langlands.Geometry.Analytic.SemilinearEquivariantEtaleSite

/-! # Statement: continuity of coefficient actions on analytic scalar extensions -/

noncomputable section

open CategoryTheory

universe u v z

namespace Langlands.Analytic.SpaceOverField

/-- Statement: let `e : K ⟶ L` be an isometric embedding of complete ultrametric fields, `X` a
Hausdorff analytic space over `K`, and `φ` a homomorphism from a topological group `G` to the
isometric automorphisms of `L` over `K` such that every orbit map `g ↦ φ(g)(a)`, `a ∈ L`, is
continuous. Then the action of `G` on the scalar extension of `X` to `L` through the coefficient
lifts satisfies the continuity tests on affinoid domains and their functions. -/
def CoefficientActionContinuityStatement : Prop :=
  ∀ {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
    (X : K.CompatibleAnalyticCategory.{u, v})
    (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : G →* CoefficientAutomorphisms e),
    T2Space (K.underlyingSpace.obj X) →
    (∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a) →
    IsContinuousSemilinearAction ((coefficientAnalyticAction e X).comp φ)

end Langlands.Analytic.SpaceOverField
