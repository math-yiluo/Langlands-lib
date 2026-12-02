import Langlands.Geometry.Building.BruhatTitsCompletionCertificateStatement
import Langlands.Geometry.Building.DepthZero.Statement

/-! # The depth-zero consumer on the descended Bruhat–Tits building -/

universe u

open AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- A single valid Bruhat–Tits assignment supplies unramified descent and the
depth-zero conclusions on each assigned datum. -/
def ConstructedDepthZeroConsumerStatement : Prop :=
  ∃ B : KPBuildingAssignment.{u}, B.IsValid ∧
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G),
      let D := B.datum F G hG
      D.SatisfiesUnramifiedDescent ∧ D.DepthZeroConclusions hG

end Langlands.Geometry.Building
