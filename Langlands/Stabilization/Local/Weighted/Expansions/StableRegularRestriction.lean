import Langlands.Stabilization.Local.Weighted.Expansions.StableTestLift
import Langlands.Stabilization.Local.Weighted.Expansions.RegularRestriction
import Langlands.Stabilization.Local.Weighted.StableCentral

/-! # Stable restriction on strongly regular support -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
  {t : LocalTriplet X} {u : LocalTriplet H} {L : SourceLevi X M} {K : SourceLevi H R}

/-- Regular support in the ambient space and stability in the Levi. -/
def regularStableGeom (S : StableInputs t L) : Submodule ℂ (Dist M.tests) :=
  regularGeom L ⊓ stableDual M.tests (sourceRows M S.levi)

set_option maxHeartbeats 1200000 in
/-- The restriction diagrams and smaller-group induction data of III.2.8. -/
structure StableRegularRestriction (S : StableInputs t L) (T : StableInputs u K)
    (B : LocalSystemB X) (B' : LocalSystemB H) (D : TestRestriction X H)
    (P : TestRestriction M R) where
  ordinary : OrdinaryRestriction (S.invariant B) (T.invariant B') D P.res
  classes : ∀ p : Regular M.α, ∃ (q : Regular R.α)
    (e : ↥(S.levi.classes p).reps ≃ ↥(T.levi.classes q).reps),
    ∀ r, Nonempty (RegularOrbitMap P r.val (e r).val)
  index : S.E.K ≃ T.E.K
  centers : ∀ j, MatchedCenters 1 (matrixCenterIndex (S.E.entry j).datum)
    1 (matrixCenterIndex (T.E.entry (index j)).datum)
  restrict : ∀ j, (T.E.target (index j)).Y.tests.Q →ₗ[ℂ] (S.E.target j).Y.tests.Q
  square : ∀ j f, (S.E.entry j).transfer (D.res f) = restrict j ((T.E.entry (index j)).transfer f)
  lower : ∀ j (v : stableSourceGeom M S.levi), v.val ∈ regularGeom L →
    ∀ w : stableSourceGeom R T.levi, w.val = P.res.dualMap v.val →
    ∀ f, S.lower B j v (restrict j f) = T.lower B' (index j) w f

/-- Restriction of stable regular rows, equality of coefficients and
stable weighted integrals, then descent of measured regular stability. -/
def StableRegularRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
    {t : LocalTriplet X} {u : LocalTriplet H} {L : SourceLevi X M} {K : SourceLevi H R}
    (S : StableInputs t L) (T : StableInputs u K) (B : LocalSystemB X) (B' : LocalSystemB H)
    (D : TestRestriction X H) (P : TestRestriction M R) (A : StableRegularRestriction S T B B' D P),
    (∀ p : Regular M.α, ∃ q : Regular R.α,
      P.res.dualMap (stableRow M.tests (sourceRows M S.levi) p) =
        stableRow R.tests (sourceRows R T.levi) q) ∧
    (∀ j, (matrixCenterIndex (S.E.entry j).datum : ℂ)⁻¹ =
      (matrixCenterIndex (T.E.entry (A.index j)).datum : ℂ)⁻¹) ∧
    (∀ v ∈ regularStableGeom S, P.res.dualMap v ∈ regularStableGeom T ∧
      ∀ f, S.integral B v (D.res f) = T.integral B' (P.res.dualMap v) f) ∧
    (StableProductChart D S.ambient T.ambient → T.RegularStability B' → S.RegularStability B)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableRegularRestrictionStatement
