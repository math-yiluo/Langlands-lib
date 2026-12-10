import Langlands.Representation.RealReductive.LanglandsClassification.Data
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Standard modules in the closed positive chamber

An irreducible tempered representation of the zero Levi and a closed-chamber
exponent give a standard module by normalized Hilbert induction.
-/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The normalized Hilbert induction of an irreducible tempered representation of `M`,
with real part of the exponent in the closed positive chamber. -/
@[nolint unusedArguments]
noncomputable def standardModule
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (_hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (_hν : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → 0 ≤ (ν H).re) :
    HilbertRepresentation.{v, max v w} G :=
  P.normalizedInduction σ ν

end Langlands.RealReductive
