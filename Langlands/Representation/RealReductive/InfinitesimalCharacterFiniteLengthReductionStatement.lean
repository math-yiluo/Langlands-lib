import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-!
# Infinitesimal character and finite length

The finiteness of irreducibles at a fixed infinitesimal character suffices for
both conclusions of the infinitesimal character finite-length statement.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- In inner type, a fixed infinitesimal character has finitely many irreducible
`(𝔤_ℂ, K)`-modules up to isomorphism. -/
def InfinitesimalCharacterFinitenessStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
    ∃ (m : ℕ) (V : Fin m → Type w) (_ : ∀ i, AddCommGroup (V i))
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
          (∀ k x, e (ρX k x) = ρ i k (e x)) ∧ ∀ Y x, e (dπX Y x) = dπ i Y (e x)

/-- Finiteness of the irreducible classes at each character implies finite length
for every admissible module at that character, under the same inner-type hypothesis. -/
def InfinitesimalCharacterFiniteLengthReductionStatement : Prop :=
  InfinitesimalCharacterFinitenessStatement.{u, v, w} →
    InfinitesimalCharacterFiniteLengthStatement.{u, v, w}

end Langlands.RealReductive
