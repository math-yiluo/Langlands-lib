import Langlands.Endoscopy.Weighted.CentralProjection.HyperspecialTest
import Mathlib.NumberTheory.LocalField.Basic

/-! # Compact openness of the integral Lie lattice -/

open AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme

universe u

/-- The image of the integral tangent vectors is compact and open in the rational
Lie kernel with its Hausdorff vector space topology. -/
def ModelLatticeTopologyStatement : Prop :=
  ∀ {R : CommRingCat.{u}} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra R F], Valuation.Integers (valuation F) R →
    ∀ (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom] [Module.Finite R (Lie.identityCotangent G)]
      [TopologicalSpace (Additive (lieKernel G F))]
      [IsTopologicalAddGroup (Additive (lieKernel G F))]
      [ContinuousSMul F (Additive (lieKernel G F))] [T2Space (Additive (lieKernel G F))],
      IsCompact (modelLattice G F : Set (Additive (lieKernel G F))) ∧
      IsOpen (modelLattice G F : Set (Additive (lieKernel G F)))

end Langlands.Endoscopy.Weighted.CentralProjection
