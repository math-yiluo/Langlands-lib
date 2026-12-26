import Langlands.Stabilization.Local.WeightedReal.HeightLocalization

/-! # Fourier coordinates on the compact quotient in MW V.1.2 -/

noncomputable section

open Langlands.Analysis
open scoped ContDiff Manifold SchwartzMap

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Descent of a separating system of Schwartz functions on unitary twists.
The last equivalence is Fourier inversion between the bilinear pairing and
its localization at each height, as in MW V.1.2 (3)–(4). -/
def HeightPairingQuotientStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    (H : Y → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ H)
    (K : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) Y)) : Prop :=
  letI := testTopology E Y
  ∀ (ι : Type*) (P : ι → ManifoldTestFunction 𝓘(ℝ, E) Y →ₗ[ℂ] 𝓢(A, ℂ)),
    (∀ f, f ∈ K ↔ ∀ i, P i f = 0) →
    (∀ i, HeightModulation E H id (P i)) →
    (∀ i X, Continuous (fun f => heightCoefficient (P i f) X)) →
    IsClosed (K : Set (ManifoldTestFunction 𝓘(ℝ, E) Y)) ∧
    ∃ (hK : ∀ b, K ≤ K.comap (multiplyByCutoff E A hH b))
      (S : ι → (ManifoldTestFunction 𝓘(ℝ, E) Y ⧸ K) →ₗ[ℂ] 𝓢(A, ℂ))
      (I : ι → A → (ManifoldTestFunction 𝓘(ℝ, E) Y ⧸ K) →L[ℂ] ℂ),
      (∀ i f, S i (K.mkQ f) = P i f) ∧
      (∀ i X z, I i X z = heightCoefficient (S i z) X) ∧
      (∀ z w, (∀ i X, I i X z = I i X w) → z = w) ∧
      (∀ i X b z, I i X (K.mapQ K (multiplyByCutoff E A hH b) (hK b) z) =
        b.val X * I i X z) ∧
      ∀ (b : ManifoldTestFunction 𝓘(ℝ, A) A) (J : ι → 𝓢(A, ℂ)) z,
        (∀ i u, S i z u = heightPairing (fun t => J i (t + u)) b.val) ↔
        ∀ i X, I i X z = b.val X * heightCoefficient (J i) X

#check HeightPairingQuotientStatement

end Langlands.Stabilization.Local.WeightedReal
