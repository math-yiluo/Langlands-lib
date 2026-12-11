import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # A Lefschetz test for scalar infinitesimal characters -/

namespace Langlands.RealReductive

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- In a family of multiplier regularizations of the Lefschetz density, a multiplier of
radius `r` can be chosen to give the trace identity for every scalar infinitesimal
character. The family must have the multiplier action on Harish-Chandra vectors and there
must be a multiplier of radius at most `r` normalized at each character's Casimir value. -/
def LefschetzScalarTestStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (s : Fin N → ℝ), InfinitesimalBound.IsAdapted Y s →
    ∀ hΩ : R.casimir Y s ∈ R.envelopingCenter,
    ∀ [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
      (μ : Measure (⊤ : Subgroup G)) [IsFiniteMeasureOnCompacts μ],
    ∀ (F : HilbertRepresentation.{v, w₂} G) [FiniteDimensional ℂ F.Space]
      (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
      (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
      IsHarishChandraModuleOf R F.toFrechet ρF dF →
    ∀ (θF : F.Space →L[ℂ] F.Space)
      (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
      (f : CasimirMultiplier → R.biKFiniteTestFunctions) (r : ℝ), 0 ≤ r →
    (∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
        IsHarishChandraModuleOf R V.toFrechet ρ dπ →
      ∀ (χ : R.envelopingCenter →ₐ[ℂ] ℂ), HasSpecifiedInfinitesimalCharacter R dπ χ →
      ∀ (α : CasimirMultiplier) (T : V.Space →L[ℂ] V.Space),
        HasIntegratedOperator V.action ⊤ μ (f α : G → ℂ) T →
        ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
          R.IsDistributionActionValue V.action (R.densityOperator (R.lefschetzDensity F θF L))
            x.val y →
          T x.val = α.transform (χ ⟨R.casimir Y s, hΩ⟩) • y) →
    (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, ∃ α : CasimirMultiplier,
      α.radius ≤ r ∧ α.transform (χ ⟨R.casimir Y s, hΩ⟩) = 1) →
    ∃ α : CasimirMultiplier, α.radius = r ∧
      (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        χ ⟨R.casimir Y s, hΩ⟩ ∈ spectrum ℂ (UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y s)) →
        α.transform (χ ⟨R.casimir Y s, hΩ⟩) = 1) ∧
      ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
        IsHarishChandraModuleOf R V.toFrechet ρ dπ →
      ∀ (χ : R.envelopingCenter →ₐ[ℂ] ℂ), HasSpecifiedInfinitesimalCharacter R dπ χ →
      ∀ (I : V.Space →L[ℂ] V.Space)
        (A : harishChandraSpace R V.toFrechet ⊗[ℂ] harishChandraSpace R F.toFrechet →ₗ[ℂ]
          harishChandraSpace R V.toFrechet ⊗[ℂ] harishChandraSpace R F.toFrechet) (e : ℂ),
        R.HasTwistedEulerPoincare ρ dπ ρF dF L A e →
        HasTwistedTraceOn V.action R.maximalCompact R.maximalCompactHaar
          (R.lefschetzDensity F θF L) I e →
        HasTwistedTraceOn V.action ⊤ μ (f α : G → ℂ) I e

end Langlands.RealReductive
