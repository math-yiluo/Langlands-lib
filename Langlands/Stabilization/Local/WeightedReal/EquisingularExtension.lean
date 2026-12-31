import Langlands.Stabilization.Local.WeightedReal.OrbitalHeight
import Langlands.Stabilization.Local.WeightedReal.CutoffExtension

/-! # Equisingular real weighted orbital integrals on almost compact tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- At any equisingular element the quotient formula extends by absolute integration
and gives a unique continuous extension for the almost compact topology. -/
def EquisingularExtensionStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (he : Equisingular D (X.C p)) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] : Prop :=
  letI := rationalPoint_t2Space ℝ G
  letI := testTopology V (rationalPoints G)
  let m := (X.measures p).orbit dg dh
  let d := (realDiscriminantRoot θ (D.point p) : ℂ)
  let W := equisingularDensity X.A volume (X.C p) w
  Continuous (fun x => (w x : ℂ)) → (∀ x, ‖(w x : ℂ)‖ = 1) →
    ∃ J : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] ℂ, Continuous J ∧
      (∀ f, J f = equisingularJ X.A volume (X.C p) he m w f) ∧
      ∀ (n : ℕ) (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
          (v : Fin n → ℝ),
        let H := realHeight χ v
        letI := almostCompactTopology V (Fin n → ℝ) H
        ∃ hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ H,
          ∃ L : almostCompact V (Fin n → ℝ) H →ₗ[ℂ] ℂ, Continuous L ∧
            L.comp (includeCompactTest V (Fin n → ℝ) hH) = J ∧
            (∀ f, Integrable (W f.val) m.ν ∧ L f = d * ∫ q, W f.val q ∂m.ν) ∧
            (∀ (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) f,
              J (cutoffFamily V (Fin n → ℝ) H f b) = b.val (H (D.point p)) * L f) ∧
            ∀ L' : almostCompact V (Fin n → ℝ) H →ₗ[ℂ] ℂ, Continuous L' →
              L'.comp (includeCompactTest V (Fin n → ℝ) hH) = J → L' = L

#check EquisingularExtensionStatement

end Langlands.Stabilization.Local.WeightedReal
