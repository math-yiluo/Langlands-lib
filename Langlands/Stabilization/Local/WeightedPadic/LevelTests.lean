import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws

/-! # Separating Hermitian tests on fixed spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

/-- Fixed spaces admit separating pairs of linear maps into inner product spaces.
Each pair converts the reverse family into a constant multiple of an adjoint
in the two pairings and gives a uniform lower bound on the forward family. -/
def LevelTestsStatement : Prop :=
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
    ∀ (x : H) (y : K), x ≠ 0 ∨ y ≠ 0 →
    ∃ (V W : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (f : H →ₗ[ℂ] V) (g : K →ₗ[ℂ] W) (k : ℂ) (C : ℝ),
      (f x ≠ 0 ∨ g y ≠ 0) ∧ k ≠ 0 ∧ ∀ s ∈ S,
      (∀ v w, inner ℂ (f (O s w)) (f v) = k * inner ℂ (g w) (g (J s v))) ∧
      (∀ v, ‖f v‖ ≤ C * ‖g (J s v)‖)

#check LevelTestsStatement

end Langlands.Stabilization.Local.WeightedPadic
