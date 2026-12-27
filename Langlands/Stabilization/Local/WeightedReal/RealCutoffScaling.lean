import Langlands.Stabilization.Local.WeightedReal.RealCutoffPairing

/-! # MW normalization of the real pairing on almost compact tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] realPointsLocallyCompact

set_option maxHeartbeats 1600000 in
/-- The change to the Levi discriminant normalization preserves the projected
support. Its inverse on the distribution factor transports the almost compact
pairing with all its height cutoff identities to the unique MW pairing. -/
def RealCutoffScalingStatement {G M : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} {D : LeviChart θ τ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ∞ (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ)
    (hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν)
    {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
    (v : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ v)) : Prop :=
  letI := rationalPoint_t2Space ℝ G
  letI := testTopology V (rationalPoints G)
  letI := almostCompactTopology V (Fin n → ℝ) (realHeight χ v)
  let O := orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
    (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
  let K : rationalPoints M → Fin n → ℝ := fun y => realHeight χ v (D.point y)
  let raw := fun t => (⟨O t, mem_orbitalSpan O t⟩ : orbitalSpan O)
  let I := fun t : OrbitalDatum X.neutral => (realDiscriminantRoot τ t.point : ℂ) • raw t
  let Evaluates := fun (u : OrbitalDatum X.neutral → orbitalSpan O)
      (Ψ : orbitalSpan O ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
        (almostCompact V (Fin n → ℝ) (realHeight χ v) ⊗[ℂ]
          HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ)) =>
      (∀ (δ : orbitalSpan O) (dl : HaarLine.Dual (rationalPoints M))
          (ms : HaarLine.Mes (rationalPoints G)),
        Continuous (fun f => Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms))) ∧
      (∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Ψ (u t ⊗ₜ HaarLine.dualVec _ t.dg)
            (includeCompactTest V (Fin n → ℝ) hH f ⊗ₜ HaarLine.vec _ dg) =
          weightedJ X w t.point dg t.orbit.dh f) ∧
      ∀ (δ : orbitalSpan O) (dl : HaarLine.Dual (rationalPoints M))
        (ms : HaarLine.Mes (rationalPoints G))
        (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)),
        (∀ z ∈ K '' orbitalTestSupport δ.val, ∀ᶠ y in 𝓝 z, b.val y = 1) →
        ∀ f, Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms) =
          Ψ (δ ⊗ₜ dl) (includeCompactTest V (Fin n → ℝ) hH
            (cutoffFamily V (Fin n → ℝ) (realHeight χ v) f b) ⊗ₜ ms)
  Continuous (fun x => (w x : ℂ)) →
    (∀ p : rationalPoints M, IsLocallyClosed {q | (rationalTwist τ).IsConjugate ⊤ p q}) →
    (∀ (p y : rationalPoints M), ∃ e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p),
      ∀ c : X.neutral p, (e c : rationalPoints M) = y⁻¹ * c * y) →
    (∀ p : rationalPoints M,
      ((X.neutral p).subgroupOf ((rationalTwist τ).centralizer p)).FiniteIndex) →
    ElementLaws V X w → ModifiedConvergence V X w →
    OrbitalHeightStatement V X w χ v → PerturbationContinuityStatement V X w →
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin n → ℝ) ∞ K →
    (∀ δ : orbitalSpan O, (K '' orbitalTestSupport δ.val).Finite) ∧
    ∃ e : orbitalSpan O ≃ₗ[ℂ] orbitalSpan O,
      (∀ t, e (raw t) = I t) ∧
      (∀ δ, K '' orbitalTestSupport (e δ).val = K '' orbitalTestSupport δ.val) ∧
      (∀ Φ, Evaluates raw Φ ↔ Evaluates I
        (Φ.comp (e.symm.rTensor (HaarLine.Dual (rationalPoints M))).toLinearMap)) ∧
      ∃! Ψ, Evaluates I Ψ

#check RealCutoffScalingStatement

end Langlands.Stabilization.Local.WeightedReal
