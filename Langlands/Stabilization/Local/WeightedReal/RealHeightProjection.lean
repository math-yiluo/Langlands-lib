import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient

/-! # Real height projections and cutoffs for twisted Levi charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The affine map with given base point values and character restriction matrix. -/
def projectRealHeight {m n : ℕ} (R : Fin n → Fin m → ℤ)
    (u : Fin n → ℝ) (v Y : Fin m → ℝ) : Fin n → ℝ :=
  fun i => u i + ∑ k, (R i k : ℝ) * (Y k - v k)

/-- Smoothness of the real height, and the projection and cutoff properties
used in MW V.1.2–3, pp. 473–474. The chart map sends `x` to `j(x) y`. -/
def RealHeightProjectionStatement : Prop :=
  (∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
      [LocallyOfFiniteType G.X.hom] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [ChartedSpace V (rationalPoints G)]
      [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (α : G ≅ G) (n : ℕ)
      (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
      (a : Fin n → ℝ), ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a)) ∧
  ∀ (G M : GroupScheme (Spec (CommRingCat.of ℝ))) (α : G ≅ G) (β : M ≅ M)
    (j : M ⟶ G) (y : rationalPoints G) (n m : ℕ)
    (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (ψ : Fin m → {c : rationalCharacters M // characterRestrict β.hom c = c})
    (a : Fin n → ℝ) (v : Fin m → ℝ) (R : Fin n → Fin m → ℤ),
    (∀ i, characterRestrict j (χ i).val = ∑ k, R i k • (ψ k).val) →
    let P := projectRealHeight R (realHeight χ a y) v
    Continuous P ∧
    (∀ x, realHeight χ a (rationalPoints.map j x * y) = P (realHeight ψ v x)) ∧
    (∀ K : Set (Fin m → ℝ), IsCompact K →
      ∃ c : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ),
        ∀ Y ∈ K, ∀ᶠ Z in 𝓝 (P Y), c.val Z = 1) ∧
    ∀ b : ManifoldTestFunction 𝓘(ℝ, Fin m → ℝ) (Fin m → ℝ),
      ∃ c : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ),
        (∀ Y ∈ tsupport b.val, ∀ᶠ Z in 𝓝 (P Y), c.val Z = 1) ∧
        ∀ x, c.val (realHeight χ a (rationalPoints.map j x * y)) * b.val (realHeight ψ v x) =
          b.val (realHeight ψ v x)

end Langlands.Stabilization.Local.WeightedReal
