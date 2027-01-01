import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight

/-! # Coefficient identity for a continued intertwining operator -/

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral StandardChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v r t

/-- Each numerator coefficient is obtained by convolving the denominator
with integrals over compact height fibers. Tests can be any algebraic linear forms. -/
def IntertwiningCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L Q : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
    {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
    {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
    {A : IntertwinerFraction Λ H H'} {N : OpenSubgroup (rationalPoints X.G)},
    CommonLevi L Q → FullLattice Λ → N.toSubgroup ≤ L.L.chart.K →
    FixedBlock L e τ N i → FixedBlock Q e τ N j → A.Continues L Q e τ m i j →
    ∀ (v : H) (k : Q.L.chart.K) (ℓ : Module.Dual ℂ τ.π) (x : Λ),
      ℓ ((j (A.num x v)).val k.val) = ∑ y ∈ A.den.support, A.den y *
        ∫ a in {a | qHeight L e Q k.val a = x - y}, ℓ (qSection L e τ Q (i v) k.val a) ∂m.ν

#check IntertwiningCoefficientStatement

end Langlands.Stabilization.Local.WeightedPadic
