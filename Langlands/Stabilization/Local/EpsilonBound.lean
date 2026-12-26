import Langlands.Stabilization.Local.PadicTraceBound
import Langlands.Stabilization.Local.GeometricIndices
import Langlands.Endoscopy.SimultaneousTransfer.TowerIncidence

/-! # Central character, level and the epsilon trace in X.7.3 (8) -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.EpsilonBound

open GroupScheme Endoscopy.SimultaneousTransfer Weighted BaseChange HarmonicAnalysis
open PadicTraceBound HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}

/-- Pullbacks through proper normalized constant terms, and their linear combinations. -/
def induced (M : SourceSpace F) (laws : DescentLaws.{0}) : Submodule ℂ (M.tests.Q →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {T | ∃ (N : SourceSpace F) (R : SourceLevi M N), R.L.IsProper ∧
    ∃ t : N.tests.Q →ₗ[ℂ] ℂ, T = t.comp (R.constant laws)}

/-- Cuspidality in orbital coordinates at strongly regular points. -/
def Cuspidal (q : (sourceChart M).almost.Q) : Prop :=
  ∀ {N : SourceSpace F} (R : SourceLevi M N), R.L.IsProper →
    ∀ p : R.L.regular, (sourceChart M).almost.eval (R.L.ambient p) q = 0

def Acts (A : TwistedSplitComponent M.α) (χ : rationalPoints A.A.toGrp →* Circle)
    (π : Unitary.{u} M) : Prop :=
  ∀ a v, π.ρ (rationalPoints.map A.i a) v = (χ a : ℂ) • v

/-- The representation-theoretic inputs to the reduction. `E` is a chosen
family of representatives, with phases allowed for the twisting operator. -/
def Reduction (laws : DescentLaws.{0}) (A : TwistedSplitComponent M.α)
    (U : Set (rationalPoints A.A.toGrp →* Circle)) (Ω E : Set (Unitary.{u} M)) : Prop :=
  U.Finite ∧
  (∀ π ∈ Ω, ∃ χ ∈ U, Acts A χ π ∧ ∃ ρ ∈ E, Acts A χ ρ ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ π.trace - z • ρ.trace ∈ induced M laws) ∧
  ∀ χ ∈ U, ∀ K : CompactOpenSubgroup (rationalPoints M.G),
    {ρ ∈ E | Acts A χ ρ ∧ fixedVectors ρ.ρ K.toSubgroup ≠ ⊥}.Finite

/-- Summability on the realized twisted height group and the reduction of
the bound to central characters and fixed vectors. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F},
    (∀ c : HeightImage M.α → ℂ, Schwartz.RapidlyDecreasing c → Summable (fun x => ‖c x‖)) ∧
    ∀ {G : SourceSpace F} {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
      {Z : Type} [TopologicalSpace Z] (B : Twisted.Coordinates G Z)
      (f : Twisted.tests t B.P.value) (laws : DescentLaws.{0})
      (A : TwistedSplitComponent M.α) (U : Set (rationalPoints A.A.toGrp →* Circle))
      (Ω E : Set (Unitary.{u} M)),
      let q := Twisted.epsilon C B f
      Cuspidal q → Reduction laws A U Ω E →
      Schwartz.IsSchwartzClass (sourceChart M) (Unitary.trace '' E) q →
      (∀ π ∈ Ω, Summable (π.coefficients q)) ∧
      ((fun π : Unitary.{u} M => π.coefficients q) '' Ω).Finite ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ π ∈ Ω, ∀ s, ‖π.almost q s‖ ≤ c

end Langlands.Stabilization.Local.EpsilonBound
