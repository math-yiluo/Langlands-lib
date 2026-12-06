import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof

/-!
# Holomorphy of the archimedean normalized operators through a refinement of the blocks

Mœglin–Waldspurger (1989), proof of Proposition I.10, p. 639 ("un argument facile"), for
`F = ℝ` and `F = ℂ`: if every block `π_i` is an irreducible product
`ρ_{i,1}[v_{i,1}] × ⋯ × ρ_{i,r_i}[v_{i,r_i}]` of irreducible admissible blocks, the normalized
operators of `π` at `s` are holomorphic and nonzero as soon as those of the refined blocks
`ρ_{i,k}` are at the parameter `s_i + v_{i,k}`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- Refinement of the blocks, for the archimedean data `S` of `F`. Let every block `π_i` be
irreducible and admissible, with a presentation `π_i ≅ ρ_{i,1}[v_{i,1}] × ⋯ ×
ρ_{i,r_i}[v_{i,r_i}]` (`IsProductPresentation (π i) (C i) (ρ i) (v i)`) by irreducible
admissible blocks `ρ_{i,k}` of the shape `C i` of `B.size i`. Let `ρ'` be the flattened blocks
`ρ_{1,1}, …, ρ_{1,r_1}, …, ρ_{m,r_m}` of `B.flatten C` and `s'` the parameter `s_i + v_{i,k}`
at the block `ρ_{i,k}`. If `N(σ', ρ', ·)` for `ψ_a` is holomorphic at `s'` with nonzero
values for every `σ'`, then `N(σ, π, ·)` for `ψ_a` is holomorphic at `s` with nonzero values
for every `σ`. -/
def RefinementHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (C : ∀ i, BlockShape (B.size i)) (ρ : ∀ i, Blocks F (C i))
      (v : ∀ i, Fin (C i).length → ℝ),
    (∀ i k, (ρ i k).IsIrreducibleAdmissible) →
    (∀ i, IsProductPresentation (π i) (C i) (ρ i) (v i)) →
    ∀ s : Fin B.length → ℂ,
    let e := B.flattenBlockEquiv C
    let ρ' : Blocks F (B.flatten C) := fun k => ρ (e.symm k).1 (e.symm k).2
    let s' : Fin (B.flatten C).length → ℂ :=
      fun k => s (e.symm k).1 + ((v (e.symm k).1 (e.symm k).2 : ℝ) : ℂ)
    (∀ σ' : Equiv.Perm (Fin (B.flatten C).length),
      IsNormalizedHolomorphicAt S a σ' ρ' s' ∧
        ∀ A, IsNormalizedValue S a σ' ρ' s' A → A ≠ 0) →
    ∀ σ : Equiv.Perm (Fin B.length),
      IsNormalizedHolomorphicAt S a σ π s ∧
        ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0

/-- Refinement of the blocks, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def RefinementHolomorphyStatement : Prop :=
  RefinementHolomorphyFor ℝ realParameterSystem ∧ RefinementHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
