import Langlands.Stabilization.Local.Weighted.Expansions.InnerRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.FibreChange
import Langlands.Stabilization.Local.Weighted.Expansions.FibreTransfer

/-! # Transfer along an inner fibre at the Levi and ambient parameters -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}

/-- Inputs on a single pair of auxiliary charts in the restricted normalization. -/
structure MatchedFibre (A : CompactInclusion X H)
    (e : LocalWeightedDatum X (WeilAt F)) (e' : LocalWeightedDatum H (WeilAt F)) where
  target : AuxiliaryFibre e.Y e'.Y
  chart : NormFibre A target e.pair e'.pair
  factors : FibreFactors A target e.pair e'.pair
  anchor : FibreAnchor A target e.pair e'.pair

variable {e : LocalWeightedDatum M (WeilAt F)} {e' : LocalWeightedDatum R (WeilAt F)}

set_option maxHeartbeats 2000000 in
/-- Geometric input for the two transfer comparisons in III.2.9. -/
structure FibreParameters (A : AmbientTransfers X e) (A' : AmbientTransfers H e')
    (C : CompactInclusion X H) (N : CompactInclusion M R) where
  levi : MatchedFibre N e e'
  index : A.E.K ≃ A'.E.K
  ambient : ∀ j, MatchedFibre C (A.E.entry j) (A'.E.entry (index j))
  centers : ∀ j, MatchedCenters (matrixCenterIndex e.datum) (matrixCenterIndex (A.E.entry j).datum)
    (matrixCenterIndex e'.datum) (matrixCenterIndex (A'.E.entry (index j)).datum)

set_option maxHeartbeats 2800000 in
/-- Construct the two restriction squares before choosing the integrals. The
Levi transpose works on all stable geometric inputs. The auxiliary comparison
of the stable integrals is needed only on the specified subset. -/
def FibreParametersStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
    {e : LocalWeightedDatum M (WeilAt F)} {e' : LocalWeightedDatum R (WeilAt F)}
    {A : AmbientTransfers X e} {A' : AmbientTransfers H e'}
    {C : CompactInclusion X H} {N : CompactInclusion M R},
    GeometricallyInner X.α → GeometricallyInner H.α →
    GeometricallyInner M.α → GeometricallyInner R.α →
    ∀ (I : FibreParameters A A' C N) (D : TestRestriction X H) (P : TestRestriction M R),
      D.j = C.j → P.j = N.j →
      ∃ (l : FibreMaps I.levi.target) (r : ∀ j, FibreMaps (I.ambient j).target),
        (∀ v : stableGeom e.Y, e'.transfer.dualMap (l.push v).val =
          P.res.dualMap (e.transfer.dualMap v.val)) ∧
        (∀ j f, (A.E.entry j).transfer (D.res f) =
          (r j).res ((A'.E.entry (I.index j)).transfer f)) ∧
        ∀ (S : A.Rows) (T : A'.Rows) (good : Set (stableGeom e.Y)),
          (∀ j, AuxiliarySquare (S j) (T (I.index j)) good l.push (r j).res) →
          ∃ U : InnerParameters A A' S T D P good,
            U.push = l.push ∧ U.levi = l.res ∧ U.index = I.index

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreParametersStatement
