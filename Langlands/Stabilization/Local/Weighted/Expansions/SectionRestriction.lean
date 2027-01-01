import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction

/-! # Restricting compact pictures from the untwisted model -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

/-- Inclusion data at one parabolic. The modulus is compared both in ordinary
coordinates and at the chosen twisted origin. -/
structure SectionInclusion {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H X M : SourceSpace F}
    (L₀ : SourceLevi G H) (L : SourceLevi X M)
    {D : Type} [CommGroup D] [TopologicalSpace D]
    (T : TwistExtension (rationalPoints.mapEquiv G.α) (rationalPoints X.G) D)
    (V : TwistExtension (rationalPoints.mapEquiv H.α) (rationalPoints M.G) D) : Prop where
  onto : Function.Surjective V.q
  quotient : ∀ m, T.q (L.L.chart.i m) = V.q m
  levi : ∀ m, T.i (L₀.L.chart.i m) = L.L.chart.i (V.i m)
  radical : L₀.L.chart.U.map T.i = L.L.chart.U
  compact : ∀ k ∈ L₀.L.chart.K, T.i k ∈ L.L.chart.K
  ratio : ∀ m, (L.L.chart.root (V.i m) : ℂ) / (L.L.chart.root 1 : ℂ) =
    (L₀.L.chart.root m : ℂ) / (L₀.L.chart.root 1 : ℂ)
  point : T.j (L₀.L.chart.j 1) = L.L.chart.j V.t
  modulus : L.L.chart.root V.t = L₀.L.chart.root 1
  ordinary : ∀ x, rationalPoints.mapEquiv X.α (T.i x) = T.i x
  omega : ∀ x, X.D.ω (T.i x) = G.D.ω x

set_option maxHeartbeats 3000000 in
/-- The section equivalence, its extension to each compatible imaginary twist,
and the phase in the translated origin action. -/
def SectionRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H X M : SourceSpace F}
    {L₀ : SourceLevi G H} {L : SourceLevi X M}
    {D : Type} [CommGroup D] [TopologicalSpace D]
    {T : TwistExtension (rationalPoints.mapEquiv G.α) (rationalPoints X.G) D}
    {V : TwistExtension (rationalPoints.mapEquiv H.α) (rationalPoints M.G) D},
    SectionInclusion L₀ L T V →
    ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      {Y : Type w} [AddCommGroup Y] [Module ℝ Y] {Δ : AddSubgroup Y}
      (e : Weighted.HeightImage M.α ≃+ Λ) (d : Weighted.HeightImage H.α ≃+ Δ)
      (τ : TemperedOmega.{u} M) (σ : TemperedOmega.{u} H) (U : τ.π ≃ₗ[ℂ] σ.π),
    (∀ m v, U (τ.π.representation (V.i m) v) = σ.π.representation m (U v)) →
    (∀ v, U (τ.π.representation V.t (τ.A v)) = σ.A (U v)) →
    ∃ B : sections L e τ 0 ≃ₗ[ℂ] sections L₀ d σ 0,
      (∀ f x, (B f).val x = U (f.val (T.i x))) ∧
      ∀ R S, SameRestriction L e τ R → SameRestriction L₀ d σ S →
      ∀ P Q, Induces L e τ R P → Induces L₀ d σ S Q →
      ∀ (s : RealTorus Λ) (t : RealTorus Δ),
      (∀ m, phase (e ((Weighted.twistedHeight M.α).height (V.i m))) s =
        phase (d ((Weighted.twistedHeight H.α).height m)) t) →
      (∀ f x, (S t (B f)).val x = U ((R s f).val (T.i x))) ∧
      (∀ x f, B (P.ρ s (T.i x) f) = Q.ρ t x (B f)) ∧
      ∀ f, B (P.ρ s T.t (P.origin s f)) =
        phase (e ((Weighted.twistedHeight M.α).height V.t)) s • Q.origin t (B f)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SectionRestrictionStatement
