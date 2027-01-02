import Langlands.Stabilization.Local.Weighted.Expansions.RestrictedIntegral

/-! # Standard intertwining fractions on a restricted representation -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory QuotientIntegration
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w r t

set_option maxHeartbeats 4000000 in
/-- Cross multiplication on the entire complex torus and agreement of
intertwiners at matching imaginary parameters off their denominators. -/
def RestrictedFractionStatement : Prop :=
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
      {B₀ : Type r} [NormedAddCommGroup B₀] [NormedSpace ℂ B₀]
      {B₀' : Type t} [NormedAddCommGroup B₀'] [NormedSpace ℂ B₀']
      (i : B →ₗ[ℂ] sections L e τ 0) (j : B' →ₗ[ℂ] sections Q e τ 0)
      (i₀ : B₀ →ₗ[ℂ] sections L₀ d σ 0) (j₀ : B₀' →ₗ[ℂ] sections Q₀ d σ 0)
      (R : B ≃L[ℂ] B₀) (S : B' →L[ℂ] B₀'),
    Function.Injective j₀ →
    (∀ v x, (i₀ (R v)).val x = U ((i v).val (T.i x))) →
    (∀ v x, (j₀ (S v)).val x = U ((j v).val (T.i x))) →
    ∀ (emb : Δ →+ Λ) (p : Λ →+ Δ), Function.LeftInverse p emb →
    (∀ b, e ((Weighted.twistedHeight M.α).height (V.i b)) =
      emb (d ((Weighted.twistedHeight H.α).height b))) →
    ∀ (A : IntertwinerFraction Λ B B') (A₀ : IntertwinerFraction Δ B₀ B₀'),
    A.Continues L Q e τ m i j → A₀.Continues L₀ Q₀ d σ m₀ i₀ j₀ →
    (∀ (z : ComplexTwist Λ) (x : B),
      laurent A₀.den (twistValues z ∘ emb) • S (laurent A.num (twistValues z) x) =
        laurent A.den (twistValues z) • laurent A₀.num (twistValues z ∘ emb) (R x)) ∧
    ∀ (s : RealTorus Λ) (s₀ : RealTorus Δ),
    (∀ y, phase (emb y) s = phase y s₀) →
    laurent A.den (fun x => phase x s) ≠ 0 → laurent A₀.den (fun x => phase x s₀) ≠ 0 →
    ∀ x, S (A.imaginary s x) = A₀.imaginary s₀ (R x)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RestrictedFractionStatement
