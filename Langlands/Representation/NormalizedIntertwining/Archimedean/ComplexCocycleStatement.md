# The cocycle relation of the normalized intertwining operators over `ℂ`

## Statement

`ComplexNormalizedCocycleStatement` is `NormalizedCocycleFor ℂ complexParameterSystem`, the
second conjunct of `NormalizedCocycleStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle`). It says the
following. Let `a ∈ ℂˣ`, let `π_1, …, π_m` be irreducible admissible blocks of `GL(ℂ)` for a
block shape `B` of `N`, and let `σ, σ' ∈ S_m`. Let `P₁` present `N(σ, π, ·)`, `Q` present
`N(σ', σπ, ·)` (for the shape `σB` and the blocks `σπ`) and `P₃` present `N(σ'σ, π, ·)`,
all three in the sense of `IsNormalizedPresentation complexParameterSystem a`, that is, for
the additive character `ψ_a = complexScaledCharacter a` (`z ↦ ψ_ℝ(Tr(a z))`). Then for every
`s ∈ ℂ^m`

`den₃(s) • Q.num(σs) ∘ P₁.num(s) = (den₁(s) den_Q(σs)) • P₃.num(s)`

as linear maps from the `K`-finite vectors of `I(π, s)` to those of `I(σ'σπ, σ'σs)`. Where
the three denominators do not vanish this is
`N(σ', σπ, σs) ∘ N(σ, π, s) = N(σ'σ, π, s)`.

The normalizing factors of `complexParameterSystem` are formed from the complex pair
`L`- and `ε`-factors of the Langlands parameters, which for `GL_n(ℂ)` are lists of characters
of `ℂˣ`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (1), printed p. 607: for `σ, σ' ∈ S_m`,
  `N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)`, for archimedean and non-archimedean `F`.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84, Theorem 2.1, property (R2), printed p. 28, proved for archimedean
  fields in §3, printed pp. 32–38; complex groups are covered by restriction of scalars
  (p. 32).

The sources of the relation over both fields, and the comparison of the cleared identity with
MW's equality of meromorphic families, are given in the Markdown of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle`.

## Remarks

- `NormalizedCocycleStatement` is equivalent to the conjunction of
  `NormalizedCocycleFor ℝ realParameterSystem` and `ComplexNormalizedCocycleStatement`, by
  definition.
- This module states the relation over `ℂ` and does not prove it.
