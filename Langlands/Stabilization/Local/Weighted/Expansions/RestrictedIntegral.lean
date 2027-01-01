import Langlands.Stabilization.Local.Weighted.Expansions.SectionRestriction
import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining

/-! # Restriction of a standard intertwining integral -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory QuotientIntegration
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w r t

set_option maxHeartbeats 3600000 in
/-- Restriction takes an absolutely convergent standard integral in the model
to the standard integral in the source with the same coordinate operator. -/
def RestrictedIntegralStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H X M : SourceSpace F}
    {L₀ Q₀ : SourceLevi G H} {L Q : SourceLevi X M}
    {D : Type} [CommGroup D] [TopologicalSpace D]
    {T : TwistExtension (rationalPoints.mapEquiv G.α) (rationalPoints X.G) D}
    {V : TwistExtension (rationalPoints.mapEquiv H.α) (rationalPoints M.G) D},
    V.Untwists → SectionInclusion L₀ L T V → SectionInclusion Q₀ Q T V →
    ∀ (m₀ : RadicalMeasure L₀ Q₀) (m : RadicalMeasure L Q)
      (c : LeftQuotient (L₀.L.chart.U.subgroupOf Q₀.L.chart.U) ≃ᵐ
        LeftQuotient (L.L.chart.U.subgroupOf Q.L.chart.U)),
    MeasurePreserving c m₀.ν m.ν →
    (∀ (a : Q₀.L.chart.U) (b : Q.L.chart.U), T.i a.val = b.val →
      c (leftQuotientMap _ a) = leftQuotientMap _ b) →
    ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      {Y : Type w} [AddCommGroup Y] [Module ℝ Y] {Δ : AddSubgroup Y}
      {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage H.α ≃+ Δ}
      {τ : TemperedOmega.{u} M} {σ : TemperedOmega.{u} H} (U : τ.π ≃ₗ[ℂ] σ.π),
    (∀ b v, U (τ.π.representation (V.i b) v) = σ.π.representation b (U v)) →
    ∀ {B : Type r} [NormedAddCommGroup B] [NormedSpace ℂ B]
      {B' : Type t} [NormedAddCommGroup B'] [NormedSpace ℂ B']
      (i : B →ₗ[ℂ] sections L e τ 0) (j : B' →ₗ[ℂ] sections Q e τ 0)
      (i₀ : B →ₗ[ℂ] sections L₀ d σ 0) (j₀ : B' →ₗ[ℂ] sections Q₀ d σ 0),
    (∀ v x, (i₀ v).val x = U ((i v).val (T.i x))) →
    (∀ v x, (j₀ v).val x = U ((j v).val (T.i x))) →
    ∀ (z : ComplexTwist Λ) (z₀ : ComplexTwist Δ),
    (∀ b, twistValues z (e ((Weighted.twistedHeight M.α).height (V.i b))) =
      twistValues z₀ (d ((Weighted.twistedHeight H.α).height b))) →
    ∀ A, StandardIntegral L Q e τ m i j z A → StandardIntegral L₀ Q₀ d σ m₀ i₀ j₀ z₀ A

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RestrictedIntegralStatement
