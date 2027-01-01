import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws

/-! # Bounds on a simultaneous return eigenspace -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

/-- Uniform estimates and constancy of the complex phase on a common return
eigenspace containing the image of a map commuting with the mixed returns. -/
def ReturnBoundsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L Q : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
    {N : OpenSubgroup (rationalPoints X.G)} {S : Set (RealTorus Λ)}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    {i : H →ₗ[ℂ] sections L e τ 0} {j : K →ₗ[ℂ] sections Q e τ 0}
    {J : RealTorus Λ → H →L[ℂ] K} {O : RealTorus Λ → K →L[ℂ] H},
    CommonLevi L Q → N.toSubgroup ≤ L.L.chart.K →
    IsStandardFamily L Q e τ N S i j J → IsStandardFamily Q L e τ N S j i O →
    ∀ (T : H →L[ℂ] H) (b : RealTorus Λ → ℂ), T ≠ 0 →
    (∀ s ∈ S, ∀ t ∈ S, Commute T ((O s).comp (J t))) →
    (∀ s ∈ S, (O s).comp (J s) * T = b s • T) →
    ∃ (k : ℂ) (C : ℝ), k ≠ 0 ∧ 0 < C ∧ ∀ s ∈ S,
      b s = k * (‖b s‖ : ℂ) ∧ 1 ≤ C * ‖b s‖ ∧
      ‖(J s).comp T‖ ^ 2 ≤ C * ‖b s‖ ∧ ‖T.comp (O s)‖ ^ 2 ≤ C * ‖b s‖

#check ReturnBoundsStatement

end Langlands.Stabilization.Local.WeightedPadic
