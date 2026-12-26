import Langlands.Stabilization.Local.TwistedBounds
import Langlands.Stabilization.Local.TwistedPatching
import Langlands.Stabilization.Local.TwistedConstruction

/-! # The local defect on twisted orbital charts with Iwasawa data -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- The centre uses the finiteness of the local quotient at its own label. -/
def StableCoordinates.atLabel (A : StableCoordinates M) (y : A.param.T)
    (h : FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests A.coord.index {y}))) :
    GermCentre M :=
  ⟨A.param, y, A.inhabited y, A.reps y, h⟩

/-- Agreement of the uncorrected input with the regular orbit integral. -/
def RegularIntegral (C : ComparisonInputs t L) (D : ArthurData.{v} L) : Prop :=
  ∀ (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M) (f : X.tests.Test),
    C.invariant.J ⟨M.tests.eval p.val, hp⟩ f = D.integral p f

/-- Compute the normalized orbital value of the lifted test by the
transfer sum, the regular quotient integral and the proper Levi terms. -/
def OrbitFormula (C : ComparisonInputs t L) (D : ArthurData.{v} L)
    (B : StableCoordinates X) (u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac) :
    Prop :=
  ∀ p : L.L.regular, ∃ hp : M.tests.eval p.val ∈ sourceGeom M,
    ∀ d : C.E.inputs, C.E.transfer d = M.tests.eval p.val →
    ∀ (f : X.tests.Test) (hf : X.tests.classOf f ∈ tests t B.param.P.value),
      M.D.normalized M.d p.val ((twistedHeight M.α).slice ((sourceChart M).ht p.val)
        (u ⟨X.tests.classOf f, hf⟩)) =
        C.E.weighted C.stable d (X.tests.classOf f) - D.integral p f +
          ∑ l, C.invariant.lower l ⟨M.tests.eval p.val, hp⟩ (C.invariant.φ l f)

def TwistedRealizationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : ArthurData.{v} L), RegularIntegral C D →
  ∀ {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} (S : LinkData C (fun g => chart (G g)))
    {T : Type} [TopologicalSpace T] [ZeroDimensionalSpace T] [T2Space T]
    (P : OrbitParameter M.α T) (H : BoundData.{v} S P)
    (A : StableCoordinates M) (B : StableCoordinates X) (b : A.param.T → T),
    (∀ K, IsCompact K → IsCompact (b ⁻¹' K)) →
    (∀ p : L.L.regular, b (A.coord.index p.val) = P.value p.val.val) →
  ∀ (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ y, ∃ z, ∀ h k, Nonempty (GermRows I J C (A.atLabel y h) (B.atLabel z k))) →
    (∀ f : X.tests.Q, f ∈ tests t B.param.P.value ↔ Admissible t f) ∧
    Epsilon.Realizes (chart M) X.tests A.coord.index B.coord.index (exceptional t B.param.P.value)
      L.L.regular C.invariant.integral (C.E.integral C.stable) A.coord.param
      (S.ordinaryTheta - S.endoscopicTheta) (epsilon C B.coord) ∧
    (∀ y, ∀ τ ∈ sourceOver M (A.param.fibre y), ∀ f : tests t B.param.P.value,
      τ ((sourceChart M).component (A.height y) (epsilon C B.coord f)) =
        C.E.integral C.stable τ f.val - C.invariant.integral τ f.val) ∧
    (∀ δ ∈ sourceGeom M,
      Function.HasFiniteSupport (fun a => δ.comp ((sourceChart M).component a)) ∧
      ∀ f : tests t B.param.P.value,
        (∑ᶠ a, δ.comp ((sourceChart M).component a)) (epsilon C B.coord f) =
          C.E.integral C.stable δ f.val - C.invariant.integral δ f.val) ∧
    (∀ p : L.L.regular, ∃ d : C.E.inputs, C.E.transfer d = M.tests.eval p.val ∧
      ∀ i, StableSupport (C.E.levi i).Y (d i)
        ((H.labels.target i).value ⁻¹' {P.value p.val.val})) ∧
    ∃ u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac,
      (∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B.coord f ∧
        ∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup (u f).val) ∧
      OrbitFormula C D B u ∧ UniformSpectrum.{v,0} S B.coord u

end Langlands.Stabilization.Local.Twisted
