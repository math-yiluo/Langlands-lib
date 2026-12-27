import Batteries.Tactic.OpenPrivate
import Langlands.Stabilization.Geometric.LeviConstantSupport
import Langlands.Stabilization.Geometric.HeckeCompactSmooth

/-! # Smoothness of the normalized Levi constant term -/

noncomputable section

open Langlands.Global Topology
open scoped CategoryTheory.MonObj ContDiff

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group

open private Langlands.Stabilization.Geometric.GeometricTests.ArchAverage.regular from
  Langlands.Stabilization.Geometric.HeckeCompactSmooth

/-- The local condition of `SmoothOnDomain` at a point of one component. -/
def GeometricTests.SmoothAtPart {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)} {j : G.Indices V}
    (f : Z.domain V j → ℂ) (x : Z.domain V j) : Prop :=
  Langlands.Stabilization.Geometric.GeometricTests.ArchAverage.regular x f

/-- The normalized integral has the local smoothness required of a Levi test
at every point of the specified source component. -/
def LeviConstantSmoothStatement : Prop :=
  LeviConstantSupportStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (f : A.T.space),
    SmoothOnDomain A.Z A.V f.val → CompactSupportMod A.Z A.V f.val →
    ∀ a, SmoothAtPart (D.value i h f) a

end Langlands.Stabilization.Geometric
