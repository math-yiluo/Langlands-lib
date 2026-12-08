import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.SmoothVectors

/-!
# Harish-Chandra modules of Fréchet representations

For `K = R.maximalCompact`, the Harish-Chandra space is the submodule of smooth
`K`-finite vectors `V_K ∩ V^∞` (Borel–Wallach 2000, 0.2.4). The predicate
`IsHarishChandraModuleOf` specifies the actions of `K` by restriction and of
`R.complexLieAlgebra` by differentiation, with the conditions of
`R.harishChandraPair.IsGKModule` (Borel–Wallach 2000, 0.2.5–0.2.6).
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The `(𝔤_ℂ, K)`-module condition for the pair of `R`. -/
abbrev RealReductiveGroup.IsGKModule {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ R.maximalCompact V)
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  R.harishChandraPair.IsGKModule ρ dπ

variable (π : FrechetRepresentation.{v, w} G)

/-- The linear representation underlying the action on a Fréchet space. -/
abbrev FrechetRepresentation.linearRepresentation : Representation ℂ G π.Space :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.action

/-- The smooth `K`-finite vectors of `π`, with `K = R.maximalCompact`. -/
def harishChandraSpace : Submodule ℂ π.Space :=
  Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact ⊓
    smoothVectorsFrechet R π

/-- A vector is in the Harish-Chandra space exactly when it is `K`-finite and smooth. -/
theorem mem_harishChandraSpace_iff (x : π.Space) :
    x ∈ harishChandraSpace R π ↔
      x ∈ Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact ∧
        x ∈ smoothVectorsFrechet R π :=
  Iff.rfl

/-- The actions on `harishChandraSpace R π` give the Harish-Chandra module of `π` when
they agree with `π` on `K` and with its derivative on `1 ⊗ 𝔤`, and satisfy the
`(𝔤_ℂ, K)`-module condition for `R.harishChandraPair`. -/
def IsHarishChandraModuleOf
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)) : Prop :=
  (∀ (k : R.maximalCompact) (x : harishChandraSpace R π),
      (ρ k x : π.Space) = π.action (k : G) x) ∧
  (∀ (X : R.lieAlgebra) (x : harishChandraSpace R π),
      (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) = lieDerivativeFrechet R π X x) ∧
  R.IsGKModule ρ dπ

end Langlands.RealReductive
