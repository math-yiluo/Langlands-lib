import Langlands.Stabilization.Local.WeightedPadic.CofinalWeightedCharacter
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist

/-! # Twisting rational weighted characters by a smooth ambient character -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory HarmonicAnalysis
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances Spectral
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

set_option maxHeartbeats 2400000 in
/-- Character covariance in MW III.2.6, including the weight obtained by
continuation from the rational standard intertwining integrals. -/
def ChamberCharacterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)
    (τ : TemperedOmega.{u} M) (χ : rationalPoints X.G →* ℂˣ) (ψ : rationalPoints M.G →* ℂˣ)
    (ho : IsOpen (ψ.ker : Set (rationalPoints M.G))) (hu : ∀ m, ‖(ψ m : ℂ)‖ = 1)
    (ha : ∀ m, ψ (rationalPoints.mapEquiv M.α m) = ψ m),
    IsOpen (χ.ker : Set (rationalPoints X.G)) → (∀ m, χ (L.L.chart.i m) = ψ m) →
    χ (L.L.chart.j 1) = 1 → (∀ x, χ (rationalPoints.mapEquiv X.α x) = χ x) →
    C.HasCofinalWeights τ → ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
    let σ := τ.unitaryTwist ψ ho hu ha
    (∃ U : C.Space τ ≃ₗ[ℂ] C.Space σ, (∀ v x, (U v).val x = (χ x : ℂ) • v.val x) ∧
      ∀ W W', C.IsWeight τ W → C.IsWeight σ W' → ∀ s v, W' s (U v) = U (W s v)) ∧
    ∀ f g : SchwartzBruhat (rationalPoints X.G), (∀ x, g x = (χ x : ℂ) * f x) →
      (∀ s, J τ s g = J σ s f) ∧
      ∀ dt y, rationalCoefficient e dt J τ y g = rationalCoefficient e dt J σ y f

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ChamberCharacterStatement
