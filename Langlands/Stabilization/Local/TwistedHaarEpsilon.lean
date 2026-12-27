import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Local.EpsilonBound
import Langlands.Stabilization.Local.Weighted.SourceStability

/-! # The cuspidal defect map with its two Haar lines -/

noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- Ordinary and individual endoscopic descent data for every proper Levi of M. -/
def DescentCoverage (C : ComparisonInputs t L) (I : ComparisonDomain) : Prop :=
  ∀ {Y : SourceSpace F} (W : SourceLevi M Y), W.L.IsProper →
    ∃ (K : SourceLevi X Y) (E : LeviTransfers K)
      (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (Λ : Type) (_ : Fintype Λ), Nonempty (InducedRows C I W K E V Λ)

/-- Almost compact classes vanishing on regular points from proper Levis. -/
def cuspAlmost (M : SourceSpace F) : Submodule ℂ (sourceChart M).almost.Q where
  carrier := {q | EpsilonBound.Cuspidal (M := M) q}
  zero_mem' := by
    intro Y W hw p
    exact map_zero _
  add_mem' := by
    intro x y hx hy Y W hw p
    rw [map_add, hx W hw p, hy W hw p, add_zero]
  smul_mem' := by
    intro c x hx Y W hw p
    rw [map_smul, hx W hw p, smul_zero]

/-- Inclusion of the restricted test space with its measure line. -/
def includeHaar (X : SourceSpace F) (T : Submodule ℂ X.tests.Q) :
    T ⊗[ℂ] HaarLine.Mes (rationalPoints X.G) →ₗ[ℂ]
      X.tests.Q ⊗[ℂ] HaarLine.Mes (rationalPoints X.G) :=
  TensorProduct.map T.subtype LinearMap.id

/-- Contract geometric distributions with the image of the map in a Levi
Haar coordinate. The weighted integrals use the measures of the source spaces. -/
def HaarIdentity (C : ComparisonInputs t L) (B : StableCoordinates X)
    (Z : Dist M.tests →ₗ[ℂ] Module.Dual ℂ (sourceChart M).almost.Q)
    (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure]
    (e : (tests t B.param.P.value) ⊗[ℂ] HaarLine.Mes (rationalPoints X.G) →ₗ[ℂ]
      (cuspAlmost M) ⊗[ℂ] HaarLine.Mes (rationalPoints M.G)) : Prop :=
  ∀ d f,
    HaarLine.pairing dm ((cuspAlmost M).subtype.dualMap.comp
      (Z.comp (sourceGeom M).subtype)) d (e f) =
    measuredValue M X (sourceGeom M) (C.E.integral C.stable) d
      (includeHaar X (tests t B.param.P.value) f) -
    measuredValue M X (sourceGeom M) C.invariant.integral d
      (includeHaar X (tests t B.param.P.value) f)

def TwistedHaarEpsilonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (_ : MeasuredPair.{v,w} C A P O)
    (B : StableCoordinates X) (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ dim : TwistedDimensionStatement.{0}, Expansions dim C I J A B) →
    DescentCoverage C I →
    (∀ f, EpsilonBound.Cuspidal (M := M) (epsilon C B.coord f)) ∧
    (∃ Z, A.coord.param.IsEvaluation Z) ∧
    ∃ e : (tests t B.param.P.value) ⊗[ℂ] HaarLine.Mes (rationalPoints X.G) →ₗ[ℂ]
        (cuspAlmost M) ⊗[ℂ] HaarLine.Mes (rationalPoints M.G),
      (∀ Z, A.coord.param.IsEvaluation Z →
        ∀ (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure],
          HaarIdentity C B Z dm e ∧ ∀ e', HaarIdentity C B Z dm e' → e' = e) ∧
      ∀ (dg : Measure (rationalPoints X.G)) (dm : Measure (rationalPoints M.G))
        [dg.IsHaarMeasure] [dm.IsHaarMeasure] f,
        (HaarLine.testCoord dm (cuspAlmost M) (e f)).val =
          ((HaarLine.ratio dm M.D.dg)⁻¹ * HaarLine.ratio dg X.D.dg) •
            epsilon C B.coord (HaarLine.testCoord dg (tests t B.param.P.value) f)

end Langlands.Stabilization.Local.Twisted
