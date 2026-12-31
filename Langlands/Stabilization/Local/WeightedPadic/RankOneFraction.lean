import Langlands.Stabilization.Local.WeightedPadic.RationalChambers
import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining

/-! # A one-variable presentation for an adjacent standard intertwiner -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- The intersection of the height lattice with a wall normal line has a
single generator. Every continued operator across this wall admits a new
presentation in this generator preserving a prescribed regular denominator
value up to nonvanishing. -/
def RankOneFractionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
    FullLattice Λ → ∀ (P Q : ↥(parabolics R a)) (v : a), IsAdjacentAlong R a P.val Q.val v →
    ∃ x : Λ, (∀ y : Λ, (∃ c : ℝ, C.realize y.val = c • v) ↔ ∃ n : ℤ, n • x = y) ∧
    ∀ (τ : TemperedOmega.{u} M) (m : RadicalMeasure (C.chart P) (C.chart Q))
      {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
      (i : H →ₗ[ℂ] sections (C.chart P) e τ 0) (j : K →ₗ[ℂ] sections (C.chart Q) e τ 0),
      Function.Injective j → ∀ A : IntertwinerFraction Λ H K,
      A.Continues (C.chart P) (C.chart Q) e τ m i j →
      ∀ z₀ : ComplexTwist Λ, laurent A.den (twistValues z₀) ≠ 0 →
      ∃ D : IntertwinerFraction Λ H K, D.Continues (C.chart P) (C.chart Q) e τ m i j ∧
        laurent D.den (twistValues z₀) ≠ 0 ∧
        (∀ y ∈ D.num.support ∪ D.den.support, ∃ n : ℤ, n • x = y) ∧
        ∀ z : ComplexTwist Λ, laurent D.den (twistValues z) • laurent A.num (twistValues z) =
          laurent A.den (twistValues z) • laurent D.num (twistValues z)

#check RankOneFractionStatement

end Langlands.Stabilization.Local.WeightedPadic
