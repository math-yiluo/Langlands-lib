import Langlands.Representation.Archimedean.DolbeaultComplex
import Langlands.Representation.RealReductive.IndexDensity
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.HarishChandraModule

/-!
# The trace of the index measure

For a Hermitian grading of the pair of a linear real reductive group and a finite-dimensional
representation `E` of `K` with its differential, the measure `φ_E dk` on `K` (`φ_E` the index
density, `dk` of mass one) acts on every admissible Hilbert representation by a trace class
operator whose trace is the Dolbeault index `I(V; E)`, and the Dolbeault cochain spaces are
finite-dimensional. No finite length is assumed (Labesse 1991, §2, p. 609, in Dolbeault form).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The trace of the index measure.** Let `Hg` be a Hermitian grading of
`R.harishChandraPair`, and `E` a finite-dimensional representation `σ_K` of
`K = R.maximalCompact` with differential `σ` (`R.IsKTypeDifferential σK σ`). Let `π` be an
admissible Hilbert representation of `G` with Harish-Chandra module `(ρ, dπ)`. Then every
Dolbeault cochain space `C^q(V; E)` is finite-dimensional, and
`∫_K φ_E(k) π(k) dk` (`φ_E = R.indexDensity Hg σK`, `dk` the Haar measure of `K` of total
mass one) is trace class with trace the Dolbeault index
`I(V; E) = ∑_q (−1)^q dim C^q(V; E)`. -/
def IndexMeasureTraceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (Hg : HermitianGrading R.harishChandraPair) (E : Type w₂) [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (σK : Representation ℂ R.maximalCompact E)
    (σ : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
    R.IsKTypeDifferential σK σ →
  ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
    IsHarishChandraModuleOf R V.toFrechet ρ dπ →
    (∀ q : ℕ, Module.Finite ℂ (Hg.dolbeaultCochains ρ dπ σK σ q)) ∧
      HasTraceOn V.action R.maximalCompact R.maximalCompactHaar (R.indexDensity Hg σK)
        (Hg.dolbeaultIndex ρ dπ σK σ : ℂ)

end Langlands.RealReductive
