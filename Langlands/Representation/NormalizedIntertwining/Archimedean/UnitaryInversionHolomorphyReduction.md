# Reduction of archimedean holomorphy at unitary inversion differences to adjacent transpositions

## Statement

`UnitaryInversionHolomorphyReductionStatement` is the implication

`NormalizedCocycleStatement → UnnormalizedPresentationExistence →
AdjacentUnitaryHolomorphyStatement → UnitaryInversionHolomorphyStatement`

between four statements about the intertwining operators of `GL_N(ℝ)` and `GL_N(ℂ)`, each a
conjunction of the case `F = ℝ` and the case `F = ℂ`:

- `NormalizedCocycleStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle`): Mœglin–Waldspurger's
  cocycle relation (1) of §I.1, `N(σ'σ, π, s) = N(σ', σπ, σs) N(σ, π, s)`, in the form of an
  identity between numerators and denominators of normalized presentations, for irreducible
  admissible blocks.
- `UnnormalizedPresentationExistence` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence`): for
  every Haar measure on `F`, irreducible admissible blocks `π` and permutation `σ`, the
  unnormalized operator `M(σ, π, ·)` has a meromorphic presentation.
- `AdjacentUnitaryHolomorphyStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphy`):
  the first assertion of MW's property (3) for the transposition `(i i+1)` of two adjacent
  blocks: for irreducible admissible unitarizable blocks and `Re(s_i - s_{i+1}) = 0`,
  `N((i i+1), π, ·)` is holomorphic at `s`.
- `UnitaryInversionHolomorphyStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphy`):
  the first assertion of (3) for every permutation: for irreducible admissible unitarizable
  blocks and `Re(s_i - s_j) = 0` for every `(i, j) ∈ inv(σ)`, `N(σ, π, ·)` is holomorphic at
  `s`.

The cocycle relation and the two holomorphy statements are taken for the same additive
characters `ψ_a` and the same parameter systems `realParameterSystem` and
`complexParameterSystem`. `UnnormalizedPresentationExistence` involves no character and no
parameter system: it quantifies over all additive Haar measures `μ` on `F`, and the
reduction uses it, for each `a`, with `μ` the self-dual Haar measure
`S.selfDualMeasure a` of `ψ_a`, which is the measure of the normalized presentations.

## Origin

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed pp. 607–608. MW state (1) and (3) on p. 607 and refer for the first
assertion of (3) to Shahidi (1983, Theorem 3.1; 1984, Theorem 5.1) and to Arthur, J. Funct.
Anal. 84 (1989), Theorem 2.1. In the proof of (2) on p. 608, MW decompose `N(σ, π, s)` by
(1) into a product of operators of elementary symmetries, each of which exchanges two
adjacent blocks; that a regular product of regular operators is regular is how holomorphy
passes from the elementary factors to `N(σ, π, ·)`. Arthur (printed p. 29) likewise defines
his normalizing factors by the product formula (2.1) in terms of those of rank one and
reduces the analytic continuation and the remaining properties of Theorem 2.1 to rank one by
the cocycle relation (R2) and induction in stages (R3).

The implication isolates this formal step for holomorphy at unitary inversion differences.
If `σ ≠ 1`, choose adjacent `i`, `j = i + 1` with `σ j < σ i` and write `σ = σ'·(i j)` with
`σ' = σ (i j)`, which has one inversion fewer than `σ`. The pair `(i, j)` lies in `inv(σ)`, so
`Re(s_i - s_j) = 0` and the adjacent case gives holomorphy of `N((i j), π, ·)` at `s`. Every
inversion `(a, b)` of `σ'` gives the inversion `((i j) a, (i j) b)` of `σ`, and
`((i j) s)_a - ((i j) s)_b = s_{(i j) a} - s_{(i j) b}`; so `σ'`, the permuted blocks
`(i j) π` and the permuted parameter `(i j) s` again satisfy the hypothesis, and holomorphy
of `N(σ', (i j) π, ·)` at `(i j) s` follows by induction on the number of inversions. The
cocycle relation then makes `N(σ, π, ·)` holomorphic at `s`. Presentations of the
unnormalized operators are needed to have normalized presentations of `N(σ, π, ·)` and of the
identity at all; in the Library's formalization a normalized presentation includes Langlands
parameters of the blocks.

For `p`-adic fields, that is finite extensions of `ℚ_p`, the Library's theorem
`Langlands.NormalizedIntertwining.normalized_holomorphic_of_adjacent` (module
`Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions`) uses the same
induction on the number of inversions. Besides the cocycle relation, the existence of
unnormalized presentations and the adjacent case, it also takes the existence of the pair
factors of the inversions (`InversionPairFactorsExistence`) as an input.

## Remarks

- The cases are taken for the same field: the case `F = ℝ` of the conclusion needs only the
  cases `F = ℝ` of the three hypotheses, and likewise for `ℂ`.
- The analytic input is `AdjacentUnitaryHolomorphyStatement`; the archimedean source MW cite
  for it is Arthur's Theorem 2.1.
- This module states the implication and does not prove it.
