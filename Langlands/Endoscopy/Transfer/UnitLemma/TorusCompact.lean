import Langlands.Endoscopy.Weighted.PinnedUnramifiedDescent
import Langlands.Endoscopy.Weighted.TwistedJordan

/-! # Compact geometric torus elements and integral coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme LocalGalois.Separable Weighted
universe u

/-- Compactness concerns the cyclic closure of each point over the separable
closure. The model is tested over its valuation ring. -/
def TorusCompactStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (M : IntegralModel ↥𝒪[F] F T.toGrp), IsReductive M.group →
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := sepClosureTopology F
    letI : TopologicalSpace (affinePoints T.toGrp A) := affinePointsTopologicalSpace T.toGrp A
    ∀ x : affinePoints T.toGrp A, Weighted.IsCompactElement x ↔ x ∈ GeometricLie.modelPoints M

end Langlands.Endoscopy.Transfer.UnitLemma
