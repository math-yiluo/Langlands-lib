import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent
import Langlands.Representation.Jacquet.Coinvariants

/-! # The normalized twisted action on radical coinvariants -/

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj MonoidAlgebra

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- On actual coinvariants of a finite-length smooth representation, the normalized
Levi action has finite length and the operator at the new origin intertwines. -/
def SourceJacquetAction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}
    (Q : SourceLevi M N) (π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)),
    π.HasFiniteLength → ∀ A : Module.End ℂ π,
    (∀ g v, π.representation (rationalPoints.mapEquiv M.α g) (A v) =
      (M.D.ω g : ℂ) • A (π.representation g v)) →
    let U := Q.L.chart.U
    let q := Jacquet.mk π.representation U
    ∃ (σ : Representation ℂ (rationalPoints N.G) (Jacquet.Coinvariants π.representation U))
      (B : Module.End ℂ (Jacquet.Coinvariants π.representation U)),
      IsAdmissible σ ∧ IsFiniteLength ℂ[rationalPoints N.G] σ.asModule ∧
      (∀ m v, σ m (q v) = ((Q.L.chart.root 1 : ℂ) / (Q.L.chart.root m : ℂ)) •
        q (π.representation (Q.L.chart.i m) v)) ∧
      (∀ v, B (q v) = (Q.L.chart.root 1 : ℂ)⁻¹ • q (π.representation Q.L.z (A v))) ∧
      ∀ m w, σ (rationalPoints.mapEquiv N.α m) (B w) =
        (N.D.ω m : ℂ) • B (σ m w)

#check SourceJacquetAction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
