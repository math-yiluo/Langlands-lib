import Langlands.Stabilization.Local.Elimination

/-! # Relative cuspidality and exceptional tests in MW X.3.4–X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.RelativeComparison
open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic EllipticPairing
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- Interpolation in both arguments and the second remark of X.3.4.
Only elliptic values on the exceptional-vanishing subspace are needed
on and above the distinguished Levi. -/
def Statement : Prop :=
  TemperedTraceStatement.{u,0} → TorusSeparation.Statement.{0} →
  TwistInterpolation.Statement.{u} → Elimination.Statement.{u} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {Z : Type} [TopologicalSpace Z]
    (q : rationalPoints G.G → Z) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} {e : Weighted.HeightImage G.α ≃+ Λ}
    (D : TraceOrbits.{u,0} e) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    AdmissibleCharacter G → Elimination.comparison S q D σ →
    ((∀ f g, S.relative g → S.vanishes f g) ↔
      ∀ f ∈ Twisted.tests t q, S.relative f →
        ∀ g ∈ Twisted.tests t q, S.relative g → S.vanishes f g) ∧
    (S.probes q → (∀ i f, IsLocallyConstant ((S.P i).diff f)) →
      (∀ i, (S.P i).above (S.P S.m) → ∀ f ∈ Twisted.tests t q,
        ∀ a, (S.P i).diff f a = 0) →
      (∀ f g, S.relative g → S.left f g = 0 ∧ S.right f g = 0) ∧
      (∀ i g, S.relative g → ∀ a, (S.P i).diff g a = 0) ∧
      ∀ f a, (S.P S.m).diff f a = 0)

end Langlands.Stabilization.Local.RelativeComparison

#check Langlands.Stabilization.Local.RelativeComparison.Statement
