import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # Compact densities on representations with scalar Casimir -/

namespace Langlands.RealReductive

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Regularize one compact density with a prescribed Casimir multiplier. The action formula
uses only scalar action of the individual Casimir element on the Harish-Chandra module. -/
def CasimirDensityRegularizationStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  ∀ (B : R.CasimirForm) {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ),
    B.IsAdaptedBasis Y s → R.casimir Y s ∈ R.envelopingCenter →
  ∀ μ : Measure (⊤ : Subgroup G), μ.IsHaarMeasure →
  ∀ h : G → ℂ, R.IsKFiniteDensity h → R.densityOperator h ∈ R.kFiniteDistributionAlgebra →
  ∀ α : CasimirMultiplier, ∃ φ : R.biKFiniteTestFunctions,
    tsupport (φ : G → ℂ) ⊆ R.cartanTube B α.radius ∧
    ∀ V : HilbertRepresentation.{v, w} G, IsAdmissibleLC V.action R.maximalCompact →
    ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
      IsHarishChandraModuleOf R V.toFrechet ρ dπ →
    ∀ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) =
      algebraMap ℂ (Module.End ℂ (harishChandraSpace R V.toFrechet)) c →
    ∀ (T : V.Space →L[ℂ] V.Space), HasIntegratedOperator V.action ⊤ μ (φ : G → ℂ) T →
    ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
      R.IsDistributionActionValue V.action (R.densityOperator h) x.val y →
      T x.val = α.transform c • y

end Langlands.RealReductive
