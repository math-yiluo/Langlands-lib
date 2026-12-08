# Gamma composition for square-integrable blocks from Levi local coefficients

This module states one proposition, `SquareIntegrableGammaCompositionLeviReductionStatement`:
the hypothesis `Langlands.Shahidi.LeviPinnedLocalCoefficientGammaStatement` (module
`Shahidi/LeviPinnedLocalCoefficientStatements`) implies
`SquareIntegrableTwoBlockGammaCompositionStatement` (module `CocycleGammaSquareIntegrable`).

- The hypothesis compares local coefficients with gamma factors. Let `ψ` be a nontrivial
  unitary additive character of the p-adic field `F` and `ν` the Haar measure on `F` that
  is self-dual for `ψ`. Let `π₁` of `GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)` be irreducible
  admissible generic, and let `ω` be the central character of `π₂`. Use the product
  measures of `ν` for the intertwining integral and for both Levi-stabilized Jacquet
  functionals. Then there are rational functions `C` and `G`: `C` is the Levi-stabilized
  Shahidi local coefficient of `(π₁, π₂)` (`IsLeviShahidiLocalCoefficient`), `G` is the
  symmetric pair gamma factor of `(π₁, π̃₂)` (`IsPadicSymmetricGammaFactor`), and
  `C = ω(-1)^(m+1) G`.
- The conclusion is the gamma composition `GammaCompositionFor` (module
  `CocycleGammaComposition`) for the standard ordered pair `GL_m × GL_n` of irreducible
  admissible, essentially square-integrable blocks. Take supplied presentations `M₁`, `M₂`
  of the two opposite unnormalized intertwining operators. They use the signed lifts and the
  product of the self-dual Haar measure (`IsSelfDualUnnormalizedPresentation`). Take also
  certified gamma factors `G₁` of `(π_0, π̃_1)` and `G₂` of `(π_1, π̃_0)`
  (`IsBlockPairGammaFactor`). Then there is a nonempty open set of parameters on which
  `M₂ ∘ M₁`, multiplied by the product of the two gamma values, is the identity, at every
  point where both presentations are regular.

The hypothesis is used at the universe `max uF uV`, because the blocks of
`SquareIntegrableTwoBlockGammaCompositionStatement.{uF, uV}` have representation spaces
in that universe.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`).

- §0, printed page 70: the additive character `ψ` is nontrivial and the largest ideal of
  `F` on which `ψ` is trivial is the ring of integers `O` (conductor zero).
- Section 6, printed page 106: for irreducible admissible representations `π₁` of `G_m`
  and `π₂` of `G_n` and `w₀ = w_(m,n)`, the Plancherel constant `μ(s, π₁ ⊗ π₂)` is defined
  by `A(s, π₁ ⊗ π₂, w₀) A(-s, π₂ ⊗ π₁, w₀⁻¹) = μ(s, π₁ ⊗ π₂)⁻¹`. It depends on the
  measures defining the intertwining operators.
- Theorem 6.1 and its proof, printed page 107: let `π₁` and `π₂` be irreducible *unitary*
  non-degenerate representations of `G_m` and `G_n`, and normalize the measures defining
  the intertwining operators as in Theorem 5.1. By Proposition 3.1.1 of the paper's
  reference [19] (Shahidi 1981, printed page 334, stated there for unitary non-degenerate
  representations), `C_χ(s, π₁ ⊗ π₂) C_χ(-s, π₂ ⊗ π₁) = μ(s, π₁ ⊗ π₂)` (display (6.1.1)).
- Theorem 5.1, printed page 103, quoted again on page 107: for that normalization of
  measures, `C_χ(s, π₁ ⊗ π₂) = ω₂(-1)^m ε'(s, π₁ × π̃₂, ψ)`, where `ω₂` is the central
  character of `π₂` and `ε'(s, π₁ × π̃₂, ψ) = ε(s, π₁ × π̃₂, ψ) L(1 - s, π̃₁ × π₂) /
  L(s, π₁ × π̃₂)` is the pair gamma factor of `(π₁, π̃₂)`.

## Relation to the source

The statement takes the source's route from local coefficients to the composition of the
two opposite operators, with these changes.

- The comparison of local coefficients with gamma factors is a hypothesis. It is the
  Library's pinned formulation: Levi-stabilized Jacquet functionals, an additive character
  `ψ` of any conductor, and the product measures of the Haar measure `ν` self-dual for
  `ψ`, for every irreducible admissible generic pair. It replaces Shahidi's Theorem 5.1,
  which takes conductor zero and asserts the formula for some normalization of measures.
- The conclusion concerns irreducible admissible, essentially square-integrable blocks.
  They are generic but need not be unitary: a block may be a unitary square-integrable
  representation twisted by a real power of `|det|`. Shahidi's (6.1.1) and Theorem 6.1
  assume unitary blocks. The local-coefficient calculation behind (6.1.1), the inversion
  of the composite of the two opposite operators by the two local coefficients, needs only
  genericity of the blocks and irreducibility of the induced representation, and the
  statement asks for it in this generality.
- The conclusion asserts the identity on some nonempty open set of parameters, not for
  all `s`.
- The opposite operators are those of `GammaCompositionFor`: signed lifts of the Weyl
  elements and supplied rational presentations. The gamma factors are the certified
  factors `IsBlockPairGammaFactor` of the Langlands classification, not the factors
  `ε'` of Shahidi's Theorem 5.1.

## Expected argument

1. Essentially square-integrable irreducible blocks are generic and have central
   characters. The hypothesis, applied to `(π_0, π_1)` and to `(π_1, π_0)`, gives local
   coefficients `C₁ = ω₁(-1)^m G₁'` and `C₂ = ω₀(-1)^n G₂'`, where `m` and `n` are the
   ranks of `π_0` and `π_1`, `ω_i` is the central character of `π_i`, and `G₁'`, `G₂'` are
   symmetric gamma factors of `(π_0, π̃_1)` and `(π_1, π̃_0)`.
2. A certified factor `IsBlockPairGammaFactor` of a generic pair is a symmetric gamma
   factor of the same pair. Symmetric gamma factors are unique, so `G₁' = G₁` and
   `G₂' = G₂`.
3. The defining relation of each local coefficient continues analytically from a half
   plane to all regular parameters. The forward and the reverse unsigned intertwining
   integrals, the Jacquet functionals and the presentations of `GammaCompositionFor` all
   use the product measures of the same self-dual `ν`, so no change of Haar measure
   enters. Write `t = s₀ - s₁`. The Jacquet functional on the target of the forward
   operator is the one on the source of the reverse operator. Composing the two relations,
   on the set where the induced representation is irreducible the unsigned composite is
   the scalar `1 / (C₁(t) C₂(-t))`.
4. The signed lifts of the Weyl elements multiply the unsigned composite by
   `ω₀(-1)^n ω₁(-1)^m`. This is the product of the two central-character signs in `C₁` and
   `C₂`, so the signed composite `M₂ ∘ M₁` is `1 / (G₁ G₂)` at the spectral points of
   `t` and `-t`.
5. Each essentially square-integrable block is a unitary square-integrable block twisted
   by a real power `e_i` of `|det|`. Absorbing these twists into the parameters, the
   induced representation is irreducible on the strip `|Re(s₀ - s₁) + e₀ - e₁| < 1`.
   Intersecting the strip with the points where the gamma values are defined and nonzero
   gives the open set. The identity holds at each of its points where both presentations
   are regular.

This module states the reduction and does not prove it.
