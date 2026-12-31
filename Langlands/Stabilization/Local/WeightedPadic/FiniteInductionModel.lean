import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent

/-! # A smooth section model for finite-length twisted induction -/

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

/-- The coordinate law for sections of normalized induction. -/
def Covariant (Q : SourceLevi M N) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
    (f : rationalPoints M.G → π) : Prop :=
  ∀ m (a : Q.L.chart.U) x, f (Q.L.chart.i m * a.val * x) =
    ((Q.L.chart.root m : ℂ) / Q.L.chart.root 1) • π.representation m (f x)

/-- Evaluation realizes the full space of covariant sections with an open
right stabilizer. -/
def SectionModel (Q : SourceLevi M N) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
    (τ : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)) (ev : rationalPoints M.G → τ →ₗ[ℂ] π) : Prop :=
  (∀ w, (∀ x, ev x w = 0) → w = 0) ∧
  (∀ g w x, ev x (τ.representation g w) = ev (x * g) w) ∧
  (∀ w, Covariant Q π (fun x => ev x w)) ∧
  ∀ f, Covariant Q π f → ∀ J : OpenSubgroup (rationalPoints M.G),
    (∀ x j, j ∈ J → f (x * j) = f x) → ∃ w, ∀ x, ev x w = f x

/-- Twisted induction without a temperedness or invertibility hypothesis on
the inducing datum, in the chart normalization at zero parameter. -/
def FiniteInductionModel : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}
    (Q : SourceLevi M N) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)),
    π.HasFiniteLength → ∀ A : Module.End ℂ π,
    (∀ m v, π.representation (rationalPoints.mapEquiv N.α m) (A v) =
      (N.D.ω m : ℂ) • A (π.representation m v)) →
    ∃ (τ : SmoothRep.{0,0,u} ℂ (rationalPoints M.G))
      (ev : rationalPoints M.G → τ →ₗ[ℂ] π) (B : Module.End ℂ τ),
      τ.IsAdmissible ∧ τ.HasFiniteLength ∧ SectionModel Q π τ ev ∧
      (∀ g w, τ.representation (rationalPoints.mapEquiv M.α g) (B w) =
        (M.D.ω g : ℂ) • B (τ.representation g w)) ∧
      ∀ w m x, ev ((rationalTwist M.α).right (Q.L.chart.j m) x) (B w) =
        ((M.D.ω x : ℂ) * Q.L.chart.root m) • π.representation m (A (ev x w))

#check Covariant
#check SectionModel
#check FiniteInductionModel

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
