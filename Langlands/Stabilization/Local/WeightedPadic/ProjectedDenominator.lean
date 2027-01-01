import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight
import Langlands.Stabilization.Local.WeightedPadic.RationalChambers

/-! # Standard fractions along translates of a projected height torus -/

open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily StandardChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

/-- If the projected height still has compact fibers, the standard fraction can
be presented with denominator generically nonzero on every projected translate. -/
def ProjectedDenominatorStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {d : Weighted.HeightImage M.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L d R a) (τ : TemperedOmega.{u} M),
    FullLattice Γ → ∀ (N : OpenSubgroup (rationalPoints X.G)), N.toSubgroup ≤ (C.chart C.A.base).L.chart.K →
    ∀ (P Q : ↥(parabolics R a))
      {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (i : H →ₗ[ℂ] sections (C.chart P) d τ 0) (j : V →ₗ[ℂ] sections (C.chart Q) d τ 0),
      FixedBlock (C.chart P) d τ N i → FixedBlock (C.chart Q) d τ N j →
    ∀ (m : RadicalMeasure (C.chart P) (C.chart Q)) (A : IntertwinerFraction Γ H V),
      A.Continues (C.chart P) (C.chart Q) d τ m i j →
    ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E} (ρ : Γ →+ Λ),
      (∀ (k : (C.chart Q).L.chart.K) (x : Λ),
        IsCompact {z | ρ (qHeight (C.chart P) d (C.chart Q) k.val z) = x}) →
      ∃ A' : IntertwinerFraction Γ H V, A'.Continues (C.chart P) (C.chart Q) d τ m i j ∧
        ∀ pull : RealTorus Λ →+ RealTorus Γ, DualProjection ρ pull → ∀ ν : RealTorus Γ,
          let S := {s | laurent A'.den (fun y => phase y (ν + pull s)) ≠ 0}
          IsOpen S ∧ Dense S

#check ProjectedDenominatorStatement

end Langlands.Stabilization.Local.WeightedPadic
