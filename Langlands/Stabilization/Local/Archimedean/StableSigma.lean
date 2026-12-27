import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.Archimedean.RhoSpectrum

/-! # The stable spectral coefficient of rational theta (MW IX.6.3) -/

noncomputable section

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

open CompactSystem

universe u v w r k e d m t p

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
  (S : StableSystem.{u,v,w,r,k} A B W)
  {E : Type e} {D : Type d} [AddCommGroup D] [Module ℂ D]
  (D₀ : Submodule ℂ D) {U : Submodule ℂ (E → ℂ)} (ρ : ι → D →ₗ[ℂ] U ⊗[ℂ] D)

/-- Subtract the proper endoscopic coefficients at a fixed bottom Levi.
All multiplier spaces are realized in a common space on the imaginary axis. -/
def stableSigma : ι → D₀ →ₗ[ℂ] U ⊗[ℂ] D :=
  (measure S.dim).wf.fix (C := fun _ => D₀ →ₗ[ℂ] U ⊗[ℂ] D)
    fun G lower => (ρ G).comp D₀.subtype +
      ∑ s : S.Proper G, (-S.coeff G s) • lower (S.child G s) (S.smaller G s)

/-- MW IX.6.3 and (1). Given the ordinary Fourier identities, separation of the
coefficient tensors, stability at the smaller groups and compatibility of
constant terms with transfer, the recursively defined coefficient is uniquely
characterized by the stable height formula. It preserves induced blocks. -/
def StableSigmaStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Type d} [AddCommGroup D] [Module ℂ D]
    (D₀ : Submodule ℂ D) (U : Submodule ℂ (E → ℂ))
    (hU : ∀ u : U, Function.HasTemperateGrowth u.val) (ρ : ι → D →ₗ[ℂ] U ⊗[ℂ] D)
    {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : Row A M)
    {V : Type t} [AddCommGroup V] [Module ℂ V] {Z : Type p} [AddCommGroup Z] [Module ℂ Z]
    (pst : V →ₗ[ℂ] Z) (θ : Row A V) (J : D → E → V →ₗ[ℂ] ℂ) (Y : D₀ → E → Z →ₗ[ℂ] ℂ),
    (∀ G, Function.Injective (rhoHeights U hU I (R G))) →
    (∀ G π f X, J π X (θ G f) = heightCoefficient (rhoPairing U hU I (R G f) (ρ G π)) X) →
    (∀ π X, (Y π X).comp pst = J π.val X) →
    (∀ G s, S.Descends (fun H => pst.comp (θ H)) (S.child G s)) →
    (∀ G s f, ∃ y, S.proj (S.child G s) y = S.transfer G s f ∧ R (S.child G s) y = R G f) →
    ∀ G,
      (∀ π f X, Y π X (S.stableTheta pst θ G f) =
        heightCoefficient (rhoPairing U hU I (R G f) (stableSigma S D₀ ρ G π)) X) ∧
      (∀ σ : D₀ →ₗ[ℂ] U ⊗[ℂ] D, (∀ π f X, Y π X (S.stableTheta pst θ G f) =
        heightCoefficient (rhoPairing U hU I (R G f) (σ π)) X) → σ = stableSigma S D₀ ρ G) ∧
      ∀ L : Submodule ℂ D, (∀ H, L ≤ (LinearMap.range (L.subtype.lTensor (↥U))).comap (ρ H)) →
        L.comap D₀.subtype ≤ (LinearMap.range (L.subtype.lTensor (↥U))).comap (stableSigma S D₀ ρ G)

end Langlands.Stabilization.Local.Archimedean
