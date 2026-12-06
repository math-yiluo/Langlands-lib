import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# The archimedean normalized intertwining operators on the unitary axis

Mœglin–Waldspurger (1989), §I.1 (3), p. 607, for `F = ℝ` and `F = ℂ`: for unitarizable
blocks and `Re(s_i - s_j) = 0` on `inv(σ)`, `N(σ, π, ·)` is holomorphic at `s` and its value
is an isomorphism. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW §I.1 (3) for the archimedean data `S` of `F`: for irreducible admissible unitarizable
blocks and `Re(s_i - s_j) = 0` on `inv(σ)`, `N(σ, π, ·)` for `ψ_a` is holomorphic at `s` and
its value there is a bijective map of `(𝔤, K)`-modules. -/
def UnitaryIsomorphismFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        IsNormalizedHolomorphicAt S a σ π s ∧
          ∀ A, IsNormalizedValue S a σ π s A →
            Function.Bijective (A : inducedKFinite π s →ₗ[ℂ]
              inducedKFinite (permutedBlocks σ π) (permutedParameter σ s))

/-- MW §I.1 (3) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def UnitaryIsomorphismStatement : Prop :=
  UnitaryIsomorphismFor ℝ realParameterSystem ∧ UnitaryIsomorphismFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
