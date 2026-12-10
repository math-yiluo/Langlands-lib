import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# The Euler–Poincaré principle

For a finite-dimensional representation `F` of `G` and an admissible representation `π` of
finite length, the operator `∫_K tr F(k) det(1 − Ad(k⁻¹) | 𝔭_ℂ) π(k) dk` is trace class with
trace `ep(𝔤, K; π ⊗ F)` (Labesse 1991, Proposition 12 and its proof, for `θ = 1`).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The Euler–Poincaré principle** (Labesse 1991, Proposition 12 and its proof,
pp. 615–616, for `θ = 1`). Let `F` be a finite-dimensional continuous representation
of `G` with Harish-Chandra module `(ρF, dF)`. For every admissible Hilbert representation `π`
whose Harish-Chandra module `(ρ, dπ)` has finite length, the operator
`∫_K tr F(k) det(1 − Ad(k⁻¹) | 𝔭_ℂ) π(k) dk` (`dk` the Haar measure of mass one of `K`) is
trace class with trace `ep(𝔤, K; π ⊗ F) = ∑_q (-1)^q dim H^q(𝔤, K; π ⊗ F)`. -/
def EulerPoincarePrincipleStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (F : HilbertRepresentation.{v, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
    (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
    HasTraceOn V.action R.maximalCompact R.maximalCompactHaar (R.eulerPoincareDensity F)
      (R.eulerPoincare ρ dπ ρF dF)

end Langlands.RealReductive
