import Langlands.Ngo.Nonstandard.TorusHaar
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.IntegralModel.GeneralLinearLattice
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof

/-! # Integral models of local tori -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u

/-- Schematic closure in a standard general linear model gives an integral model. -/
theorem torusIntegralModel (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    TorusIntegralModelStatement F T := by
  intro hT
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have : Smooth T.toGrp.X.hom := hT.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F T.toGrp inferInstance inferInstance
  obtain ⟨M, _, _⟩ := integralModelSchematicClosure ↥𝒪[F] F _
    (GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)) T.toGrp ρ hρ
  exact ⟨M⟩

end Langlands.Ngo.Nonstandard
