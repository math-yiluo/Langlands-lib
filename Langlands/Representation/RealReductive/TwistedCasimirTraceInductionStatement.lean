import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.SmoothKAutomorphismDifferential

/-! # Induction on twisted coefficient traces -/

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

/-- An additive property of twisted coefficient traces reduces to the case of scalar
Casimir acting by a value of a character of the centre. -/
def TwistedCasimirTraceInductionStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (τ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra), (∀ X, τ.toMulEquiv (R.exp X) = R.exp (D X)) →
  ∀ B : R.CasimirForm, (∀ X Z, B.form (D X) (D Z) = B.form X Z) →
  ∀ {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ),
    InfinitesimalBound.IsAdapted Y s → B.IsAdaptedBasis Y s →
  ∀ hΩ : R.casimir Y s ∈ R.envelopingCenter,
  ∀ P : (G → ℂ) → Prop, P 0 → (∀ f g, P f → P g → P (f + g)) →
    (∀ (F : HilbertRepresentation.{v, w} G), FiniteDimensional ℂ F.Space →
      ∀ θF : F.Space →L[ℂ] F.Space,
        (∀ g, θF ∘L F.action g = F.action (τ.toMulEquiv g) ∘L θF) →
        θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
      ∀ z : ℂ, UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R F.toFrechet)
        (R.casimir Y s) = algebraMap ℂ (Module.End ℂ (harishChandraSpace R F.toFrechet)) z →
        (∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, χ ⟨R.casimir Y s, hΩ⟩ = z) →
        P (fun g => LinearMap.trace ℂ F.Space (F.action g ∘L θF).toLinearMap)) →
  ∀ (F : HilbertRepresentation.{v, w} G), FiniteDimensional ℂ F.Space →
  ∀ θF : F.Space →L[ℂ] F.Space, (∀ g, θF ∘L F.action g = F.action (τ.toMulEquiv g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
    P (fun g => LinearMap.trace ℂ F.Space (F.action g ∘L θF).toLinearMap)

end Langlands.RealReductive
