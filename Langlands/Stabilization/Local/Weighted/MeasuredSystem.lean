import Langlands.Stabilization.Local.Weighted.MeasuredInduction
import Langlands.Stabilization.Local.Weighted.InductionSpecialization
import Langlands.Stabilization.Local.Weighted.CorrectedLimit
import Langlands.Stabilization.Local.Weighted.TwistedCorrection

/-! # Measured intervals for comparison with a system of functions -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ]

/-- Ordinary measured intervals, together with scaled and ordinary root data
at each point. The interval at the bottom supplies the common parameters. -/
structure SystemIntervals (Y : Λ → SourceSpace F) (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  D : ∀ m, InductionInterval.{w,v} Y m E
  R : Finset E
  T : rationalPoints (Y ⊤).G → Finset E
  U : rationalPoints (Y ⊤).G → Finset E
  ρ : rationalPoints (Y ⊤).G → E → E
  τ : rationalPoints (Y ⊤).G → E → E
  χ : ∀ p, (D ⊥).D.space ⊤ → ((D ⊥).G ⊥ |>.A p).T → ℚ

namespace SystemIntervals

variable {Y : Λ → SourceSpace F} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : SystemIntervals.{w,v} Y E)

abbrev g := (H.D ⊥).G ⊥
abbrev space := (H.D ⊥).D.space
abbrev a := H.space ⊤

/-- Inverse of the flat indexing on its image. -/
def index (K : Submodule ℝ E) : Λ := Function.invFun H.space K

variable (p : rationalPoints (Y ⊤).G)

/-- Ordinary induced row, evaluated only on flats of the interval. -/
def induced (K : Submodule ℝ E) : Module.Dual ℂ (Y ⊥).tests.Q :=
  let D := H.D (H.index K)
  D.S.I.integral (D.c.dualMap (H.g.d p).val)

/-- Translated invariant row on the common ambient chart. -/
def levels (x : (Y ⊥).tests.Q) (t : (H.D ⊥).Param p) (L : Submodule ℝ E) : ℂ :=
  (H.D ⊥).level p ⊥ (H.index L) x t

variable [FiniteDimensional ℝ E] [CharZero F]

/-- The comparison value in II.1.9(5) as a functional on the test quotient. -/
def comparison : Module.Dual ℂ (Y ⊥).tests.Q :=
  let c := twistedComparisonAtOne H.a F (H.T p) (H.U p) (H.ρ p) (H.τ p) (H.χ p)
  ∑ K ∈ leviSpaces H.R H.a, leviCorrection H.R H.a K c • H.induced p K

/-- Root-line data and compatibility on the actual ambient approach filter. -/
def RootsMatch : Prop :=
  let X := (restrictedRoots H.a (H.T p ∪ H.U p)).erase 0
  (∀ β ∈ H.T p, ∃ s : ℝ, H.ρ p β = s • β) ∧
  (∀ β ∈ H.U p, ∃ s : ℝ, H.τ p β = s • β) ∧
  (∀ β ∈ H.U p, restrictedRoot H.a β ≠ 0 → restrictedRoot H.a β ∈ restrictedRoots H.a H.R) ∧
  (∀ α ∈ X, H.χ p α ≠ 0) ∧
  (∀ α ∈ X, ∀ q : ℚ, 0 < q → (q : ℝ) • α ∈ X → H.χ p ((q : ℝ) • α) = q • H.χ p α) ∧
  (∀ β ∈ H.T p ∪ H.U p,
    ∑ z ∈ rationalRay (H.T p) β, H.ρ p z = ∑ z ∈ rationalRay (H.U p) β, H.τ p z) ∧
  ∀ᶠ t in H.g.approach p, t ∈ offRationalWalls H.a F (H.T p ∪ H.U p) (H.χ p)

/-- Compatibility of ordinary coefficients and levels before taking any
limit. The scale comparison constant can depend on the point and the interval. -/
def ParametersMatch (m : Λ) : Prop :=
  let D := H.D m
  (D.G ⊥).d p = H.g.d p ∧
  ∃ (u : (H.D ⊥).Param p → D.Param p) (B : ℝ),
    Tendsto u (H.g.approach p) ((D.G ⊥).approach p) ∧ 0 < B ∧
    ∀ᶠ t in H.g.approach p, (D.G ⊥).r p (u t) ≤ B * H.g.r p t ∧
      (∀ k, D.rootCoeff p k (u t) = leviCorrection H.R H.a (D.D.space k)
        (correctionFamily H.a (projectedRho H.a (H.U p) (H.τ p))
          (fun α => rationalBase F (H.χ p α) t))) ∧
      ∀ r, r ≤ m → ∀ x, D.level p ⊥ r x (u t) = (H.D ⊥).level p ⊥ r x t

/-- A common complete interval of Levi spaces and the ordinary analytic,
compact splitting and specialization hypotheses for each inducing Levi. -/
def Compatible [Fintype Λ] : Prop :=
  IsRootSet H.R ∧ IsLeviSpace H.R H.a ∧ (∀ k, IsLeviSpace H.R (H.space k)) ∧
  (∀ K ∈ leviSpaces H.R H.a, ∃ k, H.space k = K) ∧ (∀ p, H.RootsMatch p) ∧
  ∀ m, let D := H.D m
       D.D.space = H.space ∧ D.S.FiniteDescent ∧ (∀ l, (D.G l).FiniteDescent) ∧
       (∀ p, D.Compatible p) ∧ (∀ p, D.TestSplitting p) ∧ (∀ p, D.SpecializationCharts p) ∧
       ∀ p, H.ParametersMatch p m

end SystemIntervals
end Langlands.Stabilization.Local.Weighted
