import Langlands.Stabilization.Local.WeightedReal.CutoffQuotient

/-! # Gluing compact maps determined by height coefficients -/

noncomputable section

open Langlands.Analysis
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The cutoff argument of MW V.1.2, pp. 472–473, for a quotient separated
by forms supported at specified heights. The two systems of extended forms
are constructed together with the continuous map that matches them. -/
def HeightGluingStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : X → B) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ H)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (F : Y → A) (hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, A) ∞ F)
    (K : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, V) Y))
    (hK : ∀ b, K ≤ K.comap (multiplyByCutoff V A hF b)) : Prop :=
  letI := testTopology E X
  letI := testTopology V Y
  letI := almostCompactTopology E B H
  letI := almostCompactTopology V A F
  let M := fun b => K.mapQ K (multiplyByCutoff V A hF b) (hK b)
  let e := quotientCutoffs V A F K
  IsClosed (K : Set (ManifoldTestFunction 𝓘(ℝ, V) Y)) →
  ∀ (ι : Type*) (y : ι → A) (p : A → B), Continuous p →
  ∀ (I : ι → (ManifoldTestFunction 𝓘(ℝ, V) Y ⧸ K) →L[ℂ] ℂ)
    (J : ι → ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ),
    (∀ u v, (∀ i, I i u = I i v) → u = v) →
    (∀ i b u, I i (M b u) = b.val (y i) * I i u) →
    (∀ i c f, J i (multiplyByCutoff E B hH c f) = c.val (p (y i)) * J i f) →
  ∀ T : ManifoldTestFunction 𝓘(ℝ, A) A → ManifoldTestFunction 𝓘(ℝ, E) X →L[ℂ]
      (ManifoldTestFunction 𝓘(ℝ, V) Y ⧸ K),
    (∀ b f i, I i (T b f) = b.val (y i) * J i f) →
    ∃ (U : ι → (almostCompact V A F ⧸ almostCompactKernel V A F K) →L[ℂ] ℂ)
      (W : ι → almostCompact E B H →L[ℂ] ℂ),
      (∀ i z b, I i (e z b) = b.val (y i) * U i z) ∧
      (∀ i f c, J i (cutoffFamily E B H f c) = c.val (p (y i)) * W i f) ∧
      (∀ u v, (∀ i, U i u = U i v) → u = v) ∧
      (∃! L : almostCompact E B H →L[ℂ] (almostCompact V A F ⧸ almostCompactKernel V A F K),
        ∀ i f, U i (L f) = W i f) ∧
      ∀ L : almostCompact E B H →L[ℂ] (almostCompact V A F ⧸ almostCompactKernel V A F K),
        (∀ i f, U i (L f) = W i f) →
        (∀ f b, e (L (includeCompactTest E B hH f)) b = T b f) ∧
        ∀ b c, (∀ a ∈ tsupport b.val, c.val (p a) = 1) →
          ∀ f, e (L f) b = T b (cutoffFamily E B H f c)

end Langlands.Stabilization.Local.WeightedReal
