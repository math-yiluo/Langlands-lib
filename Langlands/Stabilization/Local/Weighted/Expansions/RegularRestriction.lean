import Langlands.Stabilization.Local.Weighted.EndoscopicIndexStatement
import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement
import Langlands.Stabilization.Local.Weighted.Statements

/-! # Regular comparison by restriction from an untwisted group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Identify the two matrix indices in a single torus for the quotient
map of II.1.12(1). -/
structure CenterPresentation (m g : ℕ) where
  T : Type
  [group : CommGroup T]
  M : Subgroup T
  M' : Subgroup T
  G : Subgroup T
  G' : Subgroup T
  le : G ≤ M
  le' : G' ≤ M'
  onto : (M ⊓ M') ⊔ G' = M'
  levi : centerIndex M M' = m
  ambient : centerIndex G G' = g

attribute [instance] CenterPresentation.group

abbrev CenterPresentation.kernel {m g : ℕ} (P : CenterPresentation m g) :=
  (centerQuotientMap P.M P.M' P.G P.G').ker

/-- Comparison of the two center quotient kernels at a matched parameter. -/
structure MatchedCenters (m g n h : ℕ) where
  left : CenterPresentation m g
  right : CenterPresentation n h
  kernel : left.kernel ≃* right.kernel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
  {t : LocalTriplet X} {u : LocalTriplet H} {L : SourceLevi X M} {K : SourceLevi H R}
  {e : LocalWeightedDatum M (WeilAt F)} {e' : LocalWeightedDatum R (WeilAt F)}

set_option maxHeartbeats 1200000 in
/-- Parameters at one Levi datum. `res` and `resM` are restrictions on
invariant tests. The stable comparison is needed only on the chosen inputs. -/
structure ParameterRestriction (A : AmbientTransfers X e) (B : AmbientTransfers H e')
    (S : A.Rows) (T : B.Rows) (res : H.tests.Q →ₗ[ℂ] X.tests.Q)
    (resM : R.tests.Q →ₗ[ℂ] M.tests.Q) where
  good : Set (stableGeom e.Y)
  push : stableGeom e.Y →ₗ[ℂ] stableGeom e'.Y
  transfer : ∀ v ∈ good, e'.transfer.dualMap (push v).val = resM.dualMap (e.transfer.dualMap v.val)
  index : A.E.K ≃ B.E.K
  centers : ∀ j, MatchedCenters
    (matrixCenterIndex e.datum) (matrixCenterIndex (A.E.entry j).datum)
    (matrixCenterIndex e'.datum)
    (matrixCenterIndex (B.E.entry (index j)).datum)
  restrict : ∀ j, (B.E.target (index j)).Y.tests.Q →ₗ[ℂ] (A.E.target j).Y.tests.Q
  square : ∀ j f, (A.E.entry j).transfer (res f) = restrict j ((B.E.entry (index j)).transfer f)
  stable : ∀ j, ∀ v ∈ good, ∀ f, S j v (restrict j f) = T (index j) (push v) f

/-- The hypotheses used in III.2.9 after passing to the invariant and stable
test spaces. The spanning assumption keeps ambient regularity explicit. -/
structure RegularRestriction (C : ComparisonInputs t L) (B : ComparisonInputs u K) where
  res : H.tests.Q →ₗ[ℂ] X.tests.Q
  lift : Function.Surjective res
  resM : R.tests.Q →ₗ[ℂ] M.tests.Q
  index : C.E.Idx → B.E.Idx
  params : ∀ i, ParameterRestriction (C.E.ambient i) (B.E.ambient (index i))
    (C.stable i) (B.stable (index i)) res resM
  span : regularGeom L ≤ Submodule.span ℂ {v | ∃ i, ∃ d : stableGeom (C.E.levi i).Y, d ∈ (params i).good ∧
    (C.E.levi i).transfer.dualMap d.val = v}
  regular : ∀ v ∈ regularGeom L, resM.dualMap v ∈ regularGeom K
  ordinary : ∀ v ∈ regularGeom L, ∀ f,
    C.invariant.integral v (res f) = B.invariant.integral (resM.dualMap v) f

/-- An untwisted model with the regular assertion of III.1.1(1). -/
def HasRegularModel (C : ComparisonInputs t L) : Prop :=
  ∃ (H R : SourceSpace F) (u : LocalTriplet H) (K : SourceLevi H R) (B : ComparisonInputs u K),
    H.α = Iso.refl H.G ∧ R.α = Iso.refl R.G ∧ u.triplet.a = 1 ∧
      Nonempty (RegularRestriction C B) ∧ EndoscopicWeightedIdentityRegular B

/-- The two restriction conclusions in III.2.9 and their use with an
untwisted regular model. -/
def RegularRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (C : ComparisonInputs t L),
    (∀ {H R : SourceSpace F} (u : LocalTriplet H) (K : SourceLevi H R) (B : ComparisonInputs u K)
      (D : RegularRestriction C B),
      (∀ i j,
        let k := D.index i
        let l := (D.params i).index j
        matrixEndoscopicFactor (C.E.levi i).datum ((C.E.ambient i).E.entry j).datum =
          matrixEndoscopicFactor (B.E.levi k).datum ((B.E.ambient k).E.entry l).datum) ∧
      (∀ v ∈ regularGeom L, ∀ f, C.E.integral C.stable v (D.res f) =
        B.E.integral B.stable (D.resM.dualMap v) f) ∧
      (EndoscopicWeightedIdentityRegular B → EndoscopicWeightedIdentityRegular C)) ∧
    (HasRegularModel C → EndoscopicWeightedIdentityRegular C)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RegularRestrictionStatement
