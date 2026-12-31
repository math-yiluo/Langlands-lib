import Langlands.Representation.CuspidalInduction.CharacterFiltration
import Langlands.Representation.CuspidalInduction.PointTransport
import Langlands.Geometry.Building.GroupAxiomsExistenceProof
import Langlands.Geometry.Building.PrasadRationalProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Covering.KaplanSzpruch.LocalSplittingsProof

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.Covering.KaplanSzpruch Langlands.BruhatTits.SpecialCompact
universe k u v w z

/-- Compact induction for smooth irreducible cuspidal representations over every
coefficient field of characteristic different from the residue characteristic,
including genuine representations of finite central extensions. The point,
the inducing subspace and the map induced by inclusion are part of the conclusion.
See M. H. Weissman, *Cuspidal representations of p-adic groups are compactly induced*,
Theorem 1.1 and Theorem A.4. -/
theorem cuspidalCompactInduction {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G) :
    CuspidalInduction.CompactInductionStatement.{k,u,v,w,z} G hG := by
  let _ := hG.isAffineHom
  exact CuspidalInduction.assemble groupAxiomsExistence prasadRational jointSpecialCompactBasisExistence
    localSplittings.{u,u} localSplittings.{u,v} G hG CuspidalInduction.characterFiltration

end Langlands
