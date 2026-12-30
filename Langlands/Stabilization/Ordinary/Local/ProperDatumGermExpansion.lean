import Langlands.Stabilization.Ordinary.Local.GermTransferFilter
import Langlands.Stabilization.Ordinary.Local.GermDiagonalTransfer
import Langlands.Stabilization.Ordinary.Local.GermFibreEvaluation

/-! # Subtraction at a nonidentity elliptic Levi datum -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M}
  {P : ComparisonDomain} {Q : GermPairDomain} {H : Type} [Fintype H]
  {e : LocalWeightedDatum M (WeilAt F)}

/-- The subtraction in (6.2)–(6.3) for an elliptic datum with no identity
ambient parameter, using extensions of the stable rows. -/
def properDatumIntegral (I : InvariantInputs L) (A : AmbientTransfers X e) (W : A.Rows) :
    Dist e.Y.tests →ₗ[ℂ] Dist X.tests :=
  I.integral.comp e.transfer.dualMap - A.individual W

/-- The corresponding top term before passage to the elliptic quotient. -/
def properDatumGerm (g : Dist M.tests →ₗ[ℂ] Dist X.tests) (A : AmbientTransfers X e)
    (h : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (A.E.target j).Y.tests) :
    Dist e.Y.tests →ₗ[ℂ] Dist X.tests :=
  g.comp e.transfer.dualMap -
    endoscopicWeighted (fun j => (A.E.entry j).entry) (matrixCenterIndex e.datum) h

/-- After removing the stable diagonal in each target, the remaining
columns have lifts at the strictly intermediate Levis. -/
def ProperDatumGermRows (m : H → GermPairTerm P Q t L D)
    (A : AmbientTransfers X e) (W : A.Rows) (K : Filter (Dist e.Y.tests))
    (p : Dist e.Y.tests →ₗ[ℂ] Dist e.Y.tests)
    (R : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (A.E.target j).Y.tests) : Prop :=
  ∃ (V : H → Type) (_ : ∀ l, Fintype (V l)) (π : LeviProjection H A.E.K V),
    (∀ j, π.ambientElliptic j ∧ π.ambientIndex j = matrixCenterIndex (A.E.entry j).datum) ∧
    ∀ᶠ δ in K, ∃ Y : A.E.K → H → Dist X.tests,
      (∀ j, (A.E.entry j).transfer.dualMap (R j δ - (W j).exists_extend.choose (p δ)) =
        ∑ l, if π.leviElliptic l (π.project l j) then Y j l else 0) ∧
      ∀ l, LiftedGermRow π (matrixCenterIndex e.datum) Y l (m l).rows
        ((m l).gE (e.transfer.dualMap δ))

end

/-- The expansion after intermediate cancellation for one proper datum.
There is no descent assumption on a family of ambient weighted integrals. -/
def ProperDatumGermExpansionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain} {Q : GermPairDomain}
    (D : GermCentre M) (U : GermCentre X) (I : InvariantInputs L)
    (E : LeviTransfers L) (B : E.Fibres) (d : ∀ i, (B i).T → D.param.T),
    t.Inner → LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    (∀ i, FibreGermMap D (E.levi i) (B i) (d i)) → RationalGermCuts L D →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    D.Expansion U (equisingularSupport L) I.integral (invariantMiddle m) g →
    ∀ (i : E.Idx), (E.levi i).datum.s ∉ parameterCenter (E.levi i).dual →
    let A := E.ambient i
    let q := (stableTests (E.levi i).Y.s (B i).Q).index
    let V := d i ⁻¹' {D.c}
    let K := equisingularNear (E.levi i).Y.tests q V (d i ⁻¹' equisingularValues L D)
    let p := shalikaProjection (E.levi i).Y.tests q V
    ∀ (W : A.Rows) (R h : ∀ j, Dist (E.levi i).Y.tests →ₗ[ℂ] Dist (A.E.target j).Y.tests),
    TargetGermCharts U A.E.entry K (fun j => (W j).exists_extend.choose) R h →
    ProperDatumGermRows m A W K p R →
    (∀ j, (A.E.attached (A.E.rep j)).s ∉ parameterCenter A.E.G) ∧
    WeightedExpansion (E.levi i).Y.tests X.tests K U.index {U.c}
      (properDatumIntegral I A W) ((properDatumIntegral I A W).comp p) (properDatumGerm g A h)

end Langlands.Stabilization.Ordinary.Local
