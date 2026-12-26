import Langlands.Stabilization.Local.Weighted.Expansions.StableRegularRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.RegularFibres
import Langlands.Stabilization.Local.Weighted.Expansions.FamilyComparison

/-! # From inner restriction diagrams to system-dependent comparison -/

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
  {Y V Y' V' : StableSpace F}

/-- Realize a row on auxiliary stable quotients by evaluating a stable
recursion in invariant test coordinates, only on regular stable inputs. -/
structure AuxiliaryRow (Z : stableGeom V →ₗ[ℂ] Dist Y.tests) where
  ambient : SourceSpace F
  levi : SourceSpace F
  triplet : LocalTriplet ambient
  placement : SourceLevi ambient levi
  S : StableInputs triplet placement
  B : LocalSystemB ambient
  input : stableGeom V →ₗ[ℂ] Dist levi.tests
  test : Y.tests.Q →ₗ[ℂ] ambient.tests.Q
  value : ∀ v, input v ∈ regularStableGeom S → ∀ f, Z v f = S.integral B (input v) (test f)

/-- Compatibility of the two choices of auxiliary coordinates with
restriction. The induction diagrams concern the smaller stable recursion. -/
structure AuxiliarySquare (Z : stableGeom V →ₗ[ℂ] Dist Y.tests)
    (W : stableGeom V' →ₗ[ℂ] Dist Y'.tests) (good : Set (stableGeom V))
    (push : stableGeom V →ₗ[ℂ] stableGeom V') (res : Y'.tests.Q →ₗ[ℂ] Y.tests.Q) where
  left : AuxiliaryRow Z
  right : AuxiliaryRow W
  D : TestRestriction left.ambient right.ambient
  P : TestRestriction left.levi right.levi
  diagrams : StableRegularRestriction left.S right.S left.B right.B D P
  regular : ∀ v ∈ good, left.input v ∈ regularStableGeom left.S
  inputs : ∀ v ∈ good, right.input (push v) = P.res.dualMap (left.input v)
  tests : ∀ f, left.test (res f) = D.res (right.test f)

variable {e : LocalWeightedDatum M (WeilAt F)} {e' : LocalWeightedDatum R (WeilAt F)}

set_option maxHeartbeats 1200000 in
/-- The two transfer squares of III.2.5 and the matched center kernels
for a single pair of relevant Levi data in III.2.9. -/
structure InnerParameters (A : AmbientTransfers X e) (A' : AmbientTransfers H e')
    (S : A.Rows) (T : A'.Rows) (D : TestRestriction X H) (P : TestRestriction M R)
    (good : Set (stableGeom e.Y)) where
  levi : e'.Y.tests.Q →ₗ[ℂ] e.Y.tests.Q
  push : stableGeom e.Y →ₗ[ℂ] stableGeom e'.Y
  transpose : ∀ v ∈ good, ∀ f, (push v).val f = v.val (levi f)
  commute : ∀ f, e.transfer (P.res f) = levi (e'.transfer f)
  index : A.E.K ≃ A'.E.K
  centers : ∀ j, MatchedCenters (matrixCenterIndex e.datum) (matrixCenterIndex (A.E.entry j).datum)
    (matrixCenterIndex e'.datum) (matrixCenterIndex (A'.E.entry (index j)).datum)
  restrict : ∀ j, (A'.E.target (index j)).Y.tests.Q →ₗ[ℂ] (A.E.target j).Y.tests.Q
  square : ∀ j f, (A.E.entry j).transfer (D.res f) = restrict j ((A'.E.entry (index j)).transfer f)
  aux : ∀ j, AuxiliarySquare (S j) (T (index j)) good push (restrict j)

/-- A common untwisted model for the systems, with the regular support
parameters on the original Levi. -/
structure InnerRestriction (C : ComparisonInputsB t L) (A : ComparisonInputsB u K) where
  ambient : H.α = Iso.refl H.G
  levi : R.α = Iso.refl R.G
  D : TestRestriction X H
  P : TestRestriction M R
  chart : StableProductChart D C.inner.ambient A.inner.ambient
  fibres : RegularFibres C.E
  system : LocalSystemB X → LocalSystemB H
  stable : ∀ B, StableRegularRestriction C.inner A.inner B (system B) D P
  index : C.E.Idx → A.E.Idx
  params : ∀ B i, InnerParameters (C.E.ambient i) (A.E.ambient (index i))
    (C.variant B i) (A.variant (system B) (index i)) D P (fibres.good i)

/-- Assemble III.2.7–9 on a common model. The last implication also
uses the induction and expansion hypotheses of III.7.5. -/
def InnerRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
    {t : LocalTriplet X} {u : LocalTriplet H} {L : SourceLevi X M} {K : SourceLevi H R}
    (C : ComparisonInputsB t L) (A : ComparisonInputsB u K) (U : InnerRestriction C A)
    (laws : DescentLaws.{0}),
    (∀ B, (A.inner.RegularStability (U.system B) → C.inner.RegularStability B) ∧
      (∀ v ∈ regularGeom L, ∀ f, C.E.integral (C.variant B) v (U.D.res f) =
        A.E.integral (A.variant (U.system B)) (U.P.res.dualMap v) f) ∧
      (EndoscopicWeightedIdentityRegular (A.atSystem (U.system B)) →
        HasRegularModel (C.atSystem B) ∧ EndoscopicWeightedIdentityRegular (C.atSystem B))) ∧
    ((∀ B, EndoscopicWeightedIdentityRegular (A.atSystem (U.system B))) →
    ∀ (P : SystemDomain) (D : C.E.Fibres),
      LocalInductionHypotheses (SystemDomain.assertion P) t L →
      (∀ B, (C.atSystem B).expands) →
      (∀ B, SpanningExpansions (SystemDomain.rows P) (C.atSystem B) laws D false) →
      (∀ B, (C.atSystem B).onFibres D) ∧ EndoscopicWeightedIdentityB C)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InnerRestrictionStatement
