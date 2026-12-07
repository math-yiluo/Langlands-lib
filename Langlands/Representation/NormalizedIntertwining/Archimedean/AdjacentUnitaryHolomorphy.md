# Holomorphy of archimedean normalized operators of adjacent transpositions on the unitary axis

## Statement

`AdjacentUnitaryHolomorphyStatement` is the conjunction of
`AdjacentUnitaryHolomorphyFor ℝ realParameterSystem` and
`AdjacentUnitaryHolomorphyFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its
parameter system `S`, `AdjacentUnitaryHolomorphyFor F S` says the following. Let `a ∈ Fˣ`,
let `π_1, …, π_m` be blocks of a block shape `B` of `N` that are irreducible admissible and
unitarizable (`IsIrreducibleAdmissible`, `S.IsUnitarizable`: the Library's
`IsRealUnitarizableGKModule` or `IsComplexUnitarizableGKModule` of the block's
`(𝔤, K)`-module), let `i`, `j` be adjacent indices (`j = i + 1`), and let `s ∈ ℂ^m` with
`Re(s_i - s_j) = 0`. Then the normalized operator `N((i j), π, ·)` for the additive character
`ψ_a` of the transposition `(i j)` (`Equiv.swap i j`), which exchanges the blocks `i` and `j`,
is holomorphic at `s` (`IsNormalizedHolomorphicAt S a (Equiv.swap i j) π s`): some normalized
presentation of it has a denominator that does not vanish at `s`.

The blocks, presentations, holomorphy and the operators `N(σ, π, s)` are those of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

The inversion set `inv((i j)) = {(a, b) : a < b, (i j) b < (i j) a}` of the transposition of
two adjacent indices is `{(i, j)}`. So the hypothesis `Re(s_i - s_j) = 0` is exactly the
hypothesis `Re(s_a - s_b) = 0` for all `(a, b) ∈ inv(σ)` of
`UnitaryInversionHolomorphyFor F S` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphy`) for
`σ = (i j)`, and the normalizing factor `r((i j), π, s)` is the single factor of the pair
`(π_i, π_j)`. The statement is the case of adjacent transpositions of
`UnitaryInversionHolomorphyStatement`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (3), printed p. 607: if every `π_i` is unitary and
  `Re(s_i - s_j) = 0` for all `(i, j) ∈ inv(σ)`, then `N(σ, π, ·)` is holomorphic at `s`
  and `N(σ, π, s)` is an isomorphism. On printed p. 608 MW refer for the first assertion
  (holomorphy) to Shahidi 1983, Theorem 3.1, Shahidi 1984, Theorem 5.1, and Arthur 1989,
  Theorem 2.1. On printed p. 608 MW also decompose `N(σ, π, ·)`, by (1), into operators of
  elementary symmetries, each exchanging two adjacent blocks.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84, Theorem 2.1, printed pp. 28–29, with the archimedean case in §3, printed
  pp. 32–38. The normalized operators `R_{P'|P}(π_λ)` are meromorphic in `λ`; by (R2) with
  `P'' = P` and by (R4) the operators of a unitary `π` are unitary wherever they are defined
  on the imaginary axis, and by (R6) they are rational in the values `λ(α^∨)` for archimedean
  `F`. On printed p. 29 Arthur defines the normalizing factors of a general pair of
  parabolic subgroups by the product formula (2.1) over reduced roots, in terms of those of
  rank one, and reduces the analytic continuation and the remaining properties to the case
  of rank one by (R2) and (R3). For `GL_N`, let `M` be the Levi subgroup given by the
  blocks. The transposition of the adjacent blocks `i` and `i+1` corresponds to a pair of
  adjacent parabolic subgroups with Levi subgroup `M`. Let `L` be the Levi subgroup obtained
  from `M` by merging blocks `i` and `i+1`, so that `dim(A_M/A_L) = 1`; by (R3) the
  operator is induced from `L` to `GL_N` from the rank-one operator of `L`. For example,
  with four blocks `L` has three blocks and `dim(A_L/A_{GL_N}) = 2`. The induced modules
  between which the operator acts still involve all the blocks, and the single
  Rankin–Selberg factor normalizing it comes from the exchanged pair.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295, Theorem 3.1, printed pp. 288–289, for a
  non-archimedean field; its introduction, printed p. 271, says that for real groups the
  properties of Theorem 3.1 are verified by Arthur.

## Differences from the sources

- MW's (3) is stated for every permutation `σ`. The statement here is the case where `σ` is
  the transposition of two adjacent blocks, the rank-one case.
- Only the first assertion of (3), holomorphy, is stated; the second, that the value is an
  isomorphism, is not.
- MW work over any local field; here `F` is `ℝ` or `ℂ`.
- The operators of the Library are normalized by MW's Rankin–Selberg factor `r(σ, π, s)`,
  not by Arthur's normalizing factors.
- The hypothesis is made on all blocks, as in MW's (3). The operator acts between induced
  modules involving all the blocks, but only the two exchanged blocks enter its normalizing
  factor `r((i i+1), π, s)` and the rank-one operator of `L` from which it is induced.

## Remarks

- The same statement for `p`-adic fields is `Langlands.NormalizedIntertwining.AdjacentUnitaryHolomorphyStatement`
  (module `Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphy`).
- The module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyReduction`
  states that this statement, together with the cocycle relation and the existence of
  presentations of the unnormalized operators, implies `UnitaryInversionHolomorphyStatement`.
- This module states the property and does not prove it.
