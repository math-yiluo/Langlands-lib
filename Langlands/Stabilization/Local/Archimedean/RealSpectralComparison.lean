import Langlands.Stabilization.Local.Archimedean.StableFourierComparison
import Langlands.Stabilization.Local.Archimedean.ChamberCancellation

/-! # Spectral comparison of real ordinary and endoscopic rows (MW IX.7.4–5) -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

universe e v j d g t m p z

/-- The spectral argument after compactness of the difference and the two
splitting formulas. The elliptic tests interpolate on all ambient tests, with
zero distinguished subspace of the elliptic distribution space. -/
def RealSpectralComparisonStatement : Prop :=
  StableFourierComparisonStatement.{e,v,j,d,g,m,t} → GammaOneStatement →
  GammaContinuationStatement.{e,v,j} → GammaOneSeparationStatement.{v,j} →
  SigmaStabilityStatement.{v,j,e,d,g,t} → ChamberCancellationStatement.{e,0,0,0,0,0,0} →
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} [MeasurableSpace a] [BorelSpace a]
    (ω : parabolics Φ a → a → ℝ), Chamber.IsPartition ω →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {U : Submodule ℂ (a → ℂ)} (P : GammaPresentation U V)
      (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
      {D : Type d} [AddCommGroup D] [Module ℂ D] (L : Submodule ℂ D)
      {G : Type g} [AddCommGroup G] [Module ℂ G] {M : Type m} [AddCommGroup M] [Module ℂ M]
      (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(a, ℂ)) (R : G →ₗ[ℂ] M) {J : Type j} {τ : Type t}
      (T : EllipticTests P (⊥ : Submodule ℂ L) ⊤ (I.comp L.subtype) R J τ)
      {A : Type p} [AddCommGroup A] [Module ℂ A] (ell : Set A)
      (ρ ρ' : A →ₗ[ℂ] U ⊗[ℂ] D)
      {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (C C' B B' Q Q' : G →ₗ[ℂ] Z)
      (compact cusp : Submodule ℂ Z) (Y : A → a → a → Z →ₗ[ℂ] ℂ),
      (∀ f, C' f - C f = (B' f - B f) + (Q' f - Q f)) →
      (∀ f, C' f - C f ∈ compact) →
      (∀ f, Q' f - Q f ∈ cusp ∧ B' f - B f ∈ cusp) →
      (∀ x ∈ cusp, (∀ π ∈ ell, ∀ X, Y π 0 X x = 0) → x = 0) →
      (∀ π ∈ ell, ∀ x ∈ compact, ∀ ν X, Y π ν X x = Y π 0 X x) →
      (∀ π ∈ ell, ∀ x ∈ compact,
        ∃ F, HeightSpectrum P.axis (fun X => Y π 0 X x) F ∧ ∀ z, AnalyticAt ℂ F z) →
      (∀ b ∈ ({B, B'} : Set (G →ₗ[ℂ] Z)), ∀ π ∈ ell,
        (∀ f, ∃ h : ℝ, ∀ ν, DeepContours h ν → ∀ X, chamberRead ω (Y π) ν X (b f) = 0) ∧
        ∀ Ω, ∃ H : GammaMonomial V, ↑H ⊆ P.exceptional ∧ ∀ f ∈ T.types Ω,
          ∃ F, HeightSpectrum P.axis (fun X => Y π 0 X (b f)) F ∧
            ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → AnalyticAt ℂ F z) →
      (∀ π f X, Y π 0 X (Q f) = heightCoefficient (rhoPairing U hU I (R f) (ρ π)) X) →
      (∀ π f X, Y π 0 X (Q' f) = heightCoefficient (rhoPairing U hU I (R f) (ρ' π)) X) →
      (∀ π ∈ ell, ρ' π - ρ π ∈ LinearMap.range (L.subtype.lTensor (↥U))) →
      Function.Injective (rhoHeights U hU I R) →
      Q' = Q ∧ B' = B ∧ C' = C ∧ ρ' = ρ

end Langlands.Stabilization.Local.Archimedean
