import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.InnerType

/-! # Finiteness and finite length at a fixed infinitesimal character -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The centre of `U(𝔤_ℂ)` acts through the specified algebra character `χ`. -/
def HasSpecifiedInfinitesimalCharacter
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ z : R.envelopingCenter,
    UniversalEnvelopingAlgebra.lift ℂ dπ z.val = algebraMap ℂ (Module.End ℂ V) (χ z)

/-- In inner type, a fixed infinitesimal character has finitely many irreducible
`(𝔤_ℂ, K)`-modules up to isomorphism. Every admissible module at that character
satisfies both chain conditions on its `(𝔤_ℂ, K)`-stable subspaces. -/
def InfinitesimalCharacterFiniteLengthStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
    (∃ (m : ℕ) (V : Fin m → Type w) (_ : ∀ i, AddCommGroup (V i))
      (_ : ∀ i, Module ℂ (V i))
      (ρ : ∀ i, Representation ℂ R.maximalCompact (V i))
      (dπ : ∀ i, R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (V i)),
      (∀ i, R.IsGKModule (ρ i) (dπ i) ∧ IsIrreducibleGKModule (ρ i) (dπ i) ∧
        HasSpecifiedInfinitesimalCharacter R (dπ i) χ) ∧
      ∀ (X : Type w) [AddCommGroup X] [Module ℂ X]
        (ρX : Representation ℂ R.maximalCompact X)
        (dπX : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X),
        R.IsGKModule ρX dπX → IsIrreducibleGKModule ρX dπX →
        HasSpecifiedInfinitesimalCharacter R dπX χ →
        ∃ (i : Fin m) (e : X ≃ₗ[ℂ] V i),
          (∀ k x, e (ρX k x) = ρ i k (e x)) ∧ ∀ Y x, e (dπX Y x) = dπ i Y (e x)) ∧
    ∀ (X : Type w) [AddCommGroup X] [Module ℂ X] (ρX : Representation ℂ R.maximalCompact X)
      (dπX : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X),
      R.IsGKModule ρX dπX → IsAdmissibleGKModule ρX →
      HasSpecifiedInfinitesimalCharacter R dπX χ →
      WellFoundedLT (GKStableSubspaces ρX dπX) ∧ WellFoundedGT (GKStableSubspaces ρX dπX)

end Langlands.RealReductive
