import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing

/-! # The Levi discriminant in the real orbital pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace realPointsLocallyCompact

/-- A member of a family considered in its own span. -/
def orbitalGenerator {T P : Type*} [AddCommGroup P] [Module ℂ P] (O : T → P) (t : T) :
    orbitalSpan O := ⟨O t, mem_orbitalSpan O t⟩

/-- Insert the moving discriminant of the Levi into the raw neutral-centralizer
orbital form, as in MW I.2.4. The resulting vector lies in the same span. -/
def mwOrbitalGenerator {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom] (τ : M ≅ M)
    {N : rationalPoints M → Subgroup (rationalPoints M)}
    {P : Type*} [AddCommGroup P] [Module ℂ P] (O : OrbitalDatum N → P) (t : OrbitalDatum N) :
    orbitalSpan O := (realDiscriminantRoot τ t.point : ℂ) • orbitalGenerator O t

set_option maxHeartbeats 1000000 in
/-- The change of generators on the whole real orbital span, including singular
orbits. Precomposition with the inverse change on distributions converts the
pairing of `RealOrbitalPairingStatement` into the pairing of MW V.1.3. -/
def RealOrbitalScalingStatement {G M : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} {D : LeviChart θ τ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ∞ (rationalPoints M)] (w : rationalPoints G →* ℂˣ)
    (hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν) : Prop :=
  let O := orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
    (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
  let I := mwOrbitalGenerator τ (N := X.neutral) O
  let Evaluates := fun (u : OrbitalDatum X.neutral → orbitalSpan O)
      (Φ : orbitalSpan O ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
        (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) ⊗[ℂ]
          HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ)) =>
    ∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
      (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
      Φ (u t ⊗ₜ HaarLine.dualVec _ t.dg) (f ⊗ₜ HaarLine.vec _ dg) =
        weightedJ X w t.point dg t.orbit.dh f
  (∀ p, 0 < realDiscriminantRoot τ p) ∧
  (Continuous (fun x => (w x : ℂ)) →
    (∀ p : rationalPoints M, IsLocallyClosed {q | (rationalTwist τ).IsConjugate ⊤ p q}) →
    (∀ (p y : rationalPoints M), ∃ e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p),
      ∀ c : X.neutral p, (e c : rationalPoints M) = y⁻¹ * c * y) →
    (∀ p : rationalPoints M,
      ((X.neutral p).subgroupOf ((rationalTwist τ).centralizer p)).FiniteIndex) →
    ∃ e : orbitalSpan O ≃ₗ[ℂ] orbitalSpan O,
      (∀ t, e (orbitalGenerator O t) = I t) ∧
      (∀ e' : orbitalSpan O ≃ₗ[ℂ] orbitalSpan O,
        (∀ t, e' (orbitalGenerator O t) = I t) → e' = e) ∧
      (∀ Φ, Evaluates (orbitalGenerator O) Φ ↔ Evaluates I
        (Φ.comp (e.symm.rTensor (HaarLine.Dual (rationalPoints M))).toLinearMap)) ∧
      (ElementLaws V X w → ∃! Ψ, Evaluates I Ψ))

end Langlands.Stabilization.Local.WeightedReal
