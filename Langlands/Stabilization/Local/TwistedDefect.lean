import Langlands.Stabilization.Local.TwistedNormalization
import Langlands.Stabilization.Local.TwistedStableBound
import Langlands.Stabilization.Local.TwistedParameters

/-! # Testing the defect one Levi datum and one fibre at a time -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal
attribute [local instance] twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F}

/-- Logarithmic coordinates with the Haar normalization of the chosen hull. -/
structure Normalized (D : ArthurData.{v} L) where
  H : Geometry L
  e : D.V ≃ₗ[ℝ] H.V
  c : ℝ≥0
  aligned : Aligned H D e c
  unit : volumeFactor D c = 1

/-- Orbit and recursion inputs for the two compact terms of the link.
The ordinary row at every level uses the named equisingular integral. -/
structure GeometricRows (S : LinkData C (fun g => chart (G g))) (A : StableCoordinates M) where
  ambient : ∀ g, AmbientChart.{v} L A.param.P (G g)
  log : ∀ g, Normalized (ambient g).data
  weighted : ∀ p g f (h : (log g).H.Equi), S.J p g f =
    (log g).H.raw h ⟨p.val, (ambient g).regular p.property⟩ f
  target : ∀ i, StableParameter (C.E.levi i).Y.E A.param.T
  matching : MatchingLabels C.E A.param.P target
  compactRows : C.E.rows
  recursive : ∀ i, RecursiveRows (C.E.ambient i) (compactRows i)
  individual : ∀ i, ∀ d ∈ stableGeom (C.E.levi i).Y,
    S.individual i d = (C.E.ambient i).individual (compactRows i) d

/-- Ordinary distribution transfer of one stable geometric input. -/
def singleTransfer (C : ComparisonInputs t L) (i : C.E.Idx) :
    stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist M.tests :=
  (C.E.levi i).entry.transfer.dualMap.comp (stableGeom (C.E.levi i).Y).subtype

/-- The individual weighted integral minus the ordinary invariant integral
on the transferred distribution, in the same Haar coordinates. -/
def individualDefect (C : ComparisonInputs t L) (i : C.E.Idx) :
    stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests :=
  ((C.E.ambient i).individual (C.stable i)).comp (stableGeom (C.E.levi i).Y).subtype -
    C.invariant.integral.comp (singleTransfer C i)

def TwistedDefectStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} (S : LinkData C (fun g => chart (G g)))
    (A : StableCoordinates M) (B : StableCoordinates X) (R : GeometricRows.{v} S A)
    (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ y, ∃ z, ∀ h k, Nonempty (GermRows I J C (A.atLabel y h) (B.atLabel z k))) →
    ∀ f : tests t B.param.P.value,
    (∀ y i (d : stableGeom (C.E.levi i).Y),
      StableSupport (C.E.levi i).Y d ((R.target i).value ⁻¹' {y}) →
      singleTransfer C i d ((sourceChart M).component (A.height y) (epsilon C B.coord f)) =
        individualDefect C i d f.val) ∧
    (epsilon C B.coord f = 0 ↔ ∀ δ ∈ sourceGeom M,
      C.E.integral C.stable δ f.val = C.invariant.integral δ f.val) ∧
    (epsilon C B.coord f = 0 ↔ ∀ i d, individualDefect C i d f.val = 0) ∧
    (epsilon C B.coord f = 0 ↔ ∀ (p : L.L.regular) i (d : stableGeom (C.E.levi i).Y),
      StableSupport (C.E.levi i).Y d ((R.target i).value ⁻¹' {A.coord.index p.val}) →
        individualDefect C i d f.val = 0)

end Langlands.Stabilization.Local.Twisted
