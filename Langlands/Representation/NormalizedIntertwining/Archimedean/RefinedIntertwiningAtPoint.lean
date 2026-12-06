import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint

/-!
# Refining the blocks of an archimedean normalized operator at a point

Mœglin–Waldspurger (1989), §I.11, p. 641, for `F = ℝ` and `F = ℂ`: when every inducing block
`π_i` is a product `δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,r_i}[v_{i,r_i}]`, induction in stages
identifies `I(π, s)` with the induction of the flattened blocks `δ_{i,j}` at the parameter
`s_i + v_{i,j}`, and MW's normalized operator `N(σ, π, s)` with the normalized operator of
the flattened blocks for the permutation moving the lists of refined blocks whole. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Pointwise compatibility of MW's normalized operator with induction in stages, for the
archimedean data `S` of `F` and the additive character `ψ_c` (`c ∈ Fˣ`). Let every block
`π_i` be irreducible and admissible, with a presentation
`π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,r_i}[v_{i,r_i}]` (`IsProductPresentation (π i) (C i)
(δ i) (v i)`) by irreducible admissible blocks `δ_{i,j}` of the shape `C i` of `B.size i`.
Let `D` be the flattened blocks `δ_{1,1}, …, δ_{1,r_1}, …, δ_{m,r_m}` of `B.flatten C`, `t`
the parameter `s_i + v_{i,j}` at the block `δ_{i,j}`, and `τ` the permutation of the flattened
blocks moving the list of block `i` to the place `σ i` and keeping its inner order
(`refinedPermutation`). If `N(τ, D, ·)` is holomorphic at `t`, then `N(σ, π, ·)` is
holomorphic at `s`, and for any values `A = N(σ, π, s)` and `A' = N(τ, D, t)` there are
bijective maps of `(𝔤, K)`-modules `T₁ : I(π, s) → I(D, t)` and
`T₂ : I(σπ, σs) → I(τD, τt)` with `A' ∘ T₁ = T₂ ∘ A`. -/
def RefinedIntertwiningAtPointFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (C : BlockRefinement B)
    (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    (∀ i j, (δ i j).IsIrreducibleAdmissible) →
    (∀ i, IsProductPresentation (π i) (C i) (δ i) (v i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    let e := B.flattenBlockEquiv C
    let D : Blocks F (B.flatten C) := fun j => δ (e.symm j).1 (e.symm j).2
    let t : Fin (B.flatten C).length → ℂ :=
      fun j => s (e.symm j).1 + ((v (e.symm j).1 (e.symm j).2 : ℝ) : ℂ)
    let τ := refinedPermutation B C σ
    IsNormalizedHolomorphicAt S c τ D t →
      IsNormalizedHolomorphicAt S c σ π s ∧
        ∀ A A', IsNormalizedValue S c σ π s A → IsNormalizedValue S c τ D t A' →
          ∃ (T₁ : inducedKFinite π s →ₗ[ℂ] inducedKFinite D t)
            (T₂ : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s) →ₗ[ℂ]
              inducedKFinite (permutedBlocks τ D) (permutedParameter τ t)),
            T₁ ∈ HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
                (inducedRep D t) (inducedLie D t) ∧ Function.Bijective T₁ ∧
              T₂ ∈ HarishChandraPair.coefficientIntertwiners
                  (inducedRep (permutedBlocks σ π) (permutedParameter σ s))
                  (inducedLie (permutedBlocks σ π) (permutedParameter σ s))
                  (inducedRep (permutedBlocks τ D) (permutedParameter τ t))
                  (inducedLie (permutedBlocks τ D) (permutedParameter τ t)) ∧
                Function.Bijective T₂ ∧
              ∀ f, A'.1 (T₁ f) = T₂ (A.1 f)

/-- Pointwise compatibility with induction in stages, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def RefinedIntertwiningAtPointStatement : Prop :=
  RefinedIntertwiningAtPointFor ℝ realParameterSystem ∧
    RefinedIntertwiningAtPointFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
