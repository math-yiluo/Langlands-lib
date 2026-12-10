import Langlands.Representation.RealReductive.InductionSmoothing

/-!
# Proof of `NormalizedInductionStatement`

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact subgroup
`K`, `P : ParabolicPair R` a parabolic pair, `σ` a Hilbert representation of
`M = P.zeroLeviSubgroup` and `ν ∈ 𝔞*_ℂ`. This module proves the statement
`NormalizedInductionStatement` of the module `Induction` (Knapp 1986, *Representation Theory of
Semisimple Groups*, Ch. VII, §1, printed p. 169, and §2, (3), printed p. 170).

1. The compact picture (`normalizedInductionSpace_eq_compact`): the closure in `L²(K, E)` of the
   restrictions to `K` of the smooth vectors, `P.normalizedInductionSpace σ ν`, equals the space
   `P.normalizedInductionCompact σ` of the classes `f` with `f(k m) = σ(m)⁻¹ f(k)` for
   `m ∈ K ∩ M`. The inclusion `≤` is `normalizedInductionSpace_le_compact` (module
   `Induction`). For `≥`, the space `P.normalizedInductionSpace σ ν` is closed and contains the
   class of every continuous covariant `ψ : K → E` (`toLp_mem_normalizedInductionSpace`, module
   `InductionSmoothing`), and every closed subspace with this property contains the compact
   picture (`normalizedInductionCompact_le_of_forall`, module `InductionDensity`).
2. The continuity of the induced representation is `exists_normalizedInductionRep` (module
   `InductionRepresentation`).
-/

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- **The compact picture of the normalized induced representation**: the closure of the
restrictions to `K` of the smooth vectors is the space of all `f ∈ L²(K, E)` with
`f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`. -/
theorem normalizedInductionSpace_eq_compact :
    P.normalizedInductionSpace σ ν = P.normalizedInductionCompact σ :=
  le_antisymm (P.normalizedInductionSpace_le_compact σ ν)
    (P.normalizedInductionCompact_le_of_forall σ (Submodule.isClosed_topologicalClosure _)
      fun _ hψ => P.toLp_mem_normalizedInductionSpace σ ν hψ)

end ParabolicPair

/-- **`NormalizedInductionStatement` holds**: the compact picture
(`ParabolicPair.normalizedInductionSpace_eq_compact`) and the jointly continuous extension of
the left translation action (`ParabolicPair.exists_normalizedInductionRep`). -/
theorem normalizedInductionStatement : NormalizedInductionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ ν
  exact ⟨P.normalizedInductionSpace_eq_compact σ ν, P.exists_normalizedInductionRep σ ν⟩

end Langlands.RealReductive
