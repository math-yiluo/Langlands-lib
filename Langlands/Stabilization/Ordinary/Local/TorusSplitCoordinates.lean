import Langlands.Stabilization.Ordinary.Local.TorusTowerEvaluation
import Langlands.GroupScheme.AffinePointTopology

/-! # Coordinates for the topology on points over a splitting field -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Ordinary.Local

universe u

open TorusNorm

/-- A single choice of lattice coordinates works for the point topologies
on all topological fields above a splitting field. -/
def TorusSplitCoordinatesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∃ (I : Type u) (_ : Finite I)
      (d : cocharacterLattice (baseChanged F E T) ≃ₗ[ULift.{u} ℤ] (I → ULift.{u} ℤ)),
    ∀ (L : Type u) [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
      [TopologicalSpace L] [IsTopologicalRing L],
      letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F L)
      ∃ c : affinePoints T.toGrp (CommAlgCat.of F L) ≃* (I → Lˣ),
        IsHomeomorph c ∧ ∀ (x : Lˣ) (ν : cocharacterLattice (baseChanged F E T)) (i : I),
          c (towerEvaluation F E L T (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] ν)).toMul i =
            x ^ (d ν i).down

end Langlands.Stabilization.Ordinary.Local
