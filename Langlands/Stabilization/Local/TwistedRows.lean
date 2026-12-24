import Langlands.Stabilization.Local.EpsilonMap
import Langlands.Stabilization.Local.Weighted.Endoscopic
import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement
import Langlands.Stabilization.Local.Weighted.LocalRowsStatement

/-! # The two regular rows on a twisted Levi -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm TraceFormula.Local MeasureTheory
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Langlands.Stabilization.Local.Weighted
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

/-- The chart with normalized orbital integrals, at height zero for the chosen origin. -/
abbrev chart (M : SourceSpace F) : LeviChart where
  G := rationalPoints M.G
  A := HeightImage M.α
  height := twistedHeight M.α
  Index := Regular M.α
  orb := sourceChart M

/-- The parabolic coordinates and volume for the equisingular formula.
The base parabolic has the given twisted Levi and compact subgroup. -/
structure Geometry (L : SourceLevi X M) where
  I : Type
  [finite : Finite I]
  V : Type
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  D : ParabolicHeights X.α M.α I V
  base : D.parabolic D.base = L.L
  dV : Measure V
  [haar : dV.IsAddHaarMeasure]

attribute [instance] Geometry.finite Geometry.norm Geometry.space Geometry.dim
  Geometry.meas Geometry.borel Geometry.haar

variable {L : SourceLevi X M} {t : LocalTriplet X}

def Geometry.ambient (H : Geometry L) (p : L.L.regular) : Regular X.α :=
  ⟨H.D.point p.val.val, by
    unfold ParabolicHeights.point
    rw [H.base]
    exact p.property⟩

/-- The neutral quotient measure is the one in the simultaneous transfer source. -/
def Geometry.Equi (H : Geometry L) : Prop :=
  ∀ p : L.L.regular, H.D.Equisingular (p := p.val.val)
    (X.D.model (H.ambient p)).toSemisimpleModel

def Geometry.raw (H : Geometry L) (h : H.Equi) (p : L.L.regular) (f : X.tests.Test) : ℂ :=
  H.D.semisimpleJ H.dV (p := p.val.val) (X.D.model (H.ambient p)).toSemisimpleModel
    (h p) (X.D.neutral (H.ambient p)) X.D.ω f

/-- Compatibility of the geometric extension of the uncorrected row with
the equisingular integral at regular point masses. -/
def Geometry.Compatible (H : Geometry L) (h : H.Equi) (A : InvariantInputs L) : Prop :=
  ∀ (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M) (f : X.tests.Test),
    A.J ⟨M.tests.eval p.val, hp⟩ f = H.raw h p f

/-- This row acts on the ambient invariant classes, with no choice of a test
representative or a decomposition of the Levi mass in its definition. -/
def regularRow (C : ComparisonInputs t L) : X.tests.Q →ₗ[ℂ] (L.L.regular → ℂ) :=
  Epsilon.regularDefect (chart M) X.tests L.L.regular C.invariant.integral
    (C.E.integral C.stable)

def TwistedRowsStatement : Prop :=
  SourceStabilityLaws.{0} → LocalRowsLaws →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (H : Geometry L) (h : H.Equi), H.Compatible h C.invariant →
    ∀ p : L.L.regular,
      (∃ d, C.E.transfer d = M.tests.eval p.val) ∧
      ∀ d : C.E.inputs, C.E.transfer d = M.tests.eval p.val →
        ∃ hp : M.tests.eval p.val ∈ sourceGeom M, ∀ f : X.tests.Test,
          regularRow C (X.tests.classOf f) p =
            C.E.weighted C.stable d (X.tests.classOf f) - H.raw h p f +
            ∑ l, C.invariant.lower l ⟨M.tests.eval p.val, hp⟩ (C.invariant.φ l f)

end Langlands.Stabilization.Local.Twisted
