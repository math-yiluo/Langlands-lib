import Langlands.Stabilization.Local.Archimedean.RealEpsilon
import Langlands.Stabilization.Local.Archimedean.VerticalDivision
import Langlands.Stabilization.Local.Archimedean.StableFourierComparison

/-! # Height spectrum of the real epsilon map, IX.8.3 (2) -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer
open scoped SchwartzMap FourierTransform
namespace Langlands.Stabilization.Local.Archimedean

universe w r k l p z x b y u a j t v e

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type e} [NormedAddCommGroup E]

/-- Holomorphic numerators after clearing finitely many coroot factors over
any given compact set of real parts. The factors can depend on this set. -/
def ClearedTubes (re : V →+ E) (roots : Set (V →L[ℂ] ℂ)) (F : V → ℂ) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ (U : Set E) (L : List (TubeFactor V)) (H : V → ℂ),
    IsOpen U ∧ K ⊆ U ∧ (∀ a ∈ L, a.linear ∈ roots) ∧
    (∀ z, re z ∈ U → AnalyticAt ℂ H z) ∧ RapidOnTubes re U H ∧
    ∀ z, re z ∈ U → tubeProduct L z ≠ 0 → H z = tubeProduct L z * F z

/-- Decay for all holomorphic representatives, including across removable poles. -/
def RegularTubeDecay (re : V →+ E) (F : V → ℂ) : Prop :=
  ∀ U : Set E, IsOpen U → ∀ G : V → ℂ, (∀ z, re z ∈ U → AnalyticAt ℂ G z) →
    (∀ z, re z ∈ U → AnalyticAt ℂ F z → G z = F z) → RapidOnTubes re U G

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fourier data for one fixed elliptic reading. -/
def ClearedSpectrum (axis : E → V) (re : V →+ E) (roots : Set (V →L[ℂ] ℂ))
    (Y : E → ℂ) : Prop :=
  ∃ F, HeightSpectrum axis Y F ∧ (∀ t, AnalyticAt ℂ F (axis t)) ∧ ClearedTubes re roots F

/-- IX.8.3 (2) for the map constructed from a compact correction. -/
def RealEpsilonSpectrumStatement : Prop :=
  VerticalDivisionStatement.{v,e} →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (axis : E → V) (re : V →+ E), Continuous re → ∀ (roots : Set (V →L[ℂ] ℂ))
    (Y : E → D.V ⊥ →ₗ[ℂ] ℂ),
    (∀ q, D.FullCompact q → ∃ F, HeightSpectrum axis (fun X => Y X q) F ∧
      (∀ z, AnalyticAt ℂ F z) ∧ RapidOnTubes re Set.univ F) →
    (∀ f, ClearedSpectrum axis re roots (fun X => Y X (D.c ⊥ f))) →
    (∀ f, ClearedSpectrum axis re roots (fun X => Y X (D.c' ⊥ f))) →
    ∀ (h : D.AdmitsCorrection) (f : C.Q), ∃ (ψ : 𝓢(E, ℂ)) (F : V → ℂ),
      (∀ X, ψ X = Y X (D.epsilon h f)) ∧ (∀ t, F (axis t) = (𝓕⁻ ψ) t) ∧
      (∀ t, AnalyticAt ℂ F (axis t)) ∧ ClearedTubes re roots F ∧ RegularTubeDecay re F

end Langlands.Stabilization.Local.Archimedean
