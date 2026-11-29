import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralImage

/-! # Independence of projected cuspidal levels from the closed matrix height -/

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {s : T.toGrp ⟶ G}
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N M : ℕ} [Nonempty (Fin N)] [Nonempty (Fin M)]
  (ρ : MatrixRepresentation G (Fin N)) (τ : MatrixRepresentation G (Fin M))
  (muA : Measure (rationalPoints.map s).range) (χ : (rationalPoints.map s).range →* ℂˣ)
  (H : Subgroup (rationalPoints G))

/-- At the same compact, the projected cuspidal level span in the ambient
function space is independent of the choice of closed matrix height. -/
def RationalProjectedLevelHeightComparisonStatement : Prop :=
  IsClosedSubgroup ρ → IsClosedSubgroup τ →
    rationalCuspidalCentralLevelSpan hK hPK ρ muA χ H =
      rationalCuspidalCentralLevelSpan hK hPK τ muA χ H

end Langlands.HarishChandraSchwartz
