import Langlands.Stabilization.Local.Archimedean.StableFourierComparison
import Langlands.Stabilization.Local.Archimedean.TemperedStability
import Langlands.Stabilization.Local.Archimedean.StableSigma
import Langlands.Stabilization.Local.Archimedean.ChamberCancellation

/-! # Descent of the three real stable rows (MW IX.7.3) -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

open CompactSystem

universe e v j d u t m w y r k p z

/-- The elliptic Fourier comparison and chamber cancellation yield IX.6.1,
then the height formula and imaginary interpolation give IX.6.4. -/
def RealStableDescentStatement : Prop :=
  StableFourierComparisonStatement.{e,v,j,d,u,m,t} → GammaOneStatement →
  GammaContinuationStatement.{e,v,j} → GammaOneSeparationStatement.{v,j} →
  SigmaStabilityStatement.{v,j,e,d,u,t} → TemperedStabilityStatement.{e,d,m,u} →
  ChamberCancellationStatement.{e,0,0,0,0,0,0} →
  ∀ {ι : Type w} {A B : ι → Tests.{u,y}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,y,w,r,k} A B W) (G : ι)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} [MeasurableSpace a] [BorelSpace a]
    (ω : parabolics Φ a → a → ℝ), Chamber.IsPartition ω →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {U : Submodule ℂ (a → ℂ)} (P : GammaPresentation U V)
      (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
      {D : Type d} [AddCommGroup D] [Module ℂ D] (D₀ L : Submodule ℂ D)
      (ρ : ι → D →ₗ[ℂ] U ⊗[ℂ] D) {M : Type m} [AddCommGroup M] [Module ℂ M]
      (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(a, ℂ)) (R : (A G).Q →ₗ[ℂ] M) {J : Type j} {τ : Type t}
      (T : EllipticTests P (D₀.comap L.subtype) (LinearMap.ker (S.proj G))
        (I.comp L.subtype) R J τ)
      {N : Type p} [AddCommGroup N] [Module ℂ N] {Z : Type z} [AddCommGroup Z] [Module ℂ Z]
      (pst : N →ₗ[ℂ] Z) (c b q : Row A N) (compact cusp : Submodule ℂ Z)
      (Y : D₀ → a → a → Z →ₗ[ℂ] ℂ),
      let K := LinearMap.ker (S.proj G)
      let C := S.stableTheta pst c G
      let B' := S.stableTheta pst b G
      let Q := S.stableTheta pst q G
      let σ := stableSigma S D₀ ρ G
      (∀ f ∈ K, C f = B' f + Q f) →
      (∀ f ∈ K, C f ∈ compact) →
      (∀ f ∈ K, Q f ∈ cusp ∧ B' f ∈ cusp) →
      (∀ x ∈ cusp, (∀ π : D₀, π.val ∈ L → ∀ X, Y π 0 X x = 0) → x = 0) →
      (∀ π : D₀, π.val ∈ L → ∀ x ∈ compact, ∀ ν X, Y π ν X x = Y π 0 X x) →
      (∀ f ∈ K, ∀ π : D₀, π.val ∈ L → ∃ h : ℝ, ∀ ν, DeepContours h ν →
        ∀ X, chamberRead ω (Y π) ν X (B' f) = 0) →
      (∀ π f X, Y π 0 X (Q f) = heightCoefficient (rhoPairing U hU I (R f) (σ π)) X) →
      (∀ π : D₀, π.val ∈ L → σ π ∈ LinearMap.range (L.subtype.lTensor (↥U))) →
      (∀ π : D₀, π.val ∈ L → ∀ x ∈ compact,
        ∃ F, HeightSpectrum P.axis (fun X => Y π 0 X x) F ∧ ∀ z, AnalyticAt ℂ F z) →
      (∀ π : D₀, π.val ∈ L → ∀ Ω, ∃ H : GammaMonomial V, ↑H ⊆ P.exceptional ∧
        ∀ f ∈ T.types Ω, ∃ F, HeightSpectrum P.axis (fun X => Y π 0 X (B' f)) F ∧
          ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → AnalyticAt ℂ F z) →
      (∀ d ∈ D₀, ∀ f ∈ K, I d (R f) = 0) → UnstableInterpolation D₀ K I R →
      S.Descends (fun H => pst.comp (c H)) G ∧ S.Descends (fun H => pst.comp (b H)) G ∧
      S.Descends (fun H => pst.comp (q H)) G ∧
      ∀ π, σ π ∈ LinearMap.range (D₀.subtype.lTensor (↥U))

end Langlands.Stabilization.Local.Archimedean
