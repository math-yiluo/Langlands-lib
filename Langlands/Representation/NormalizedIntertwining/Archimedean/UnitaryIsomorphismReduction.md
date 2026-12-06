# Reduction of the archimedean unitary isomorphism statement to the cocycle relation and holomorphy

## Statement

`UnitaryIsomorphismReductionStatement` is the implication

`NormalizedCocycleStatement → UnitaryInversionHolomorphyStatement →
UnitaryIsomorphismStatement`

between three statements about the archimedean normalized intertwining operators
`N(σ, π, s)` of `GL_N(ℝ)` and `GL_N(ℂ)`, each a conjunction of the case `F = ℝ` and the case
`F = ℂ`:

- `NormalizedCocycleStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle`): Mœglin–Waldspurger's
  cocycle relation (1) of §I.1, `N(σ'σ, π, s) = N(σ', σπ, σs) N(σ, π, s)`, in the form of an
  identity between numerators and denominators of normalized presentations, for irreducible
  admissible blocks.
- `UnitaryInversionHolomorphyStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphy`):
  the first assertion of MW's property (3): for irreducible admissible unitarizable blocks and
  `Re(s_i - s_j) = 0` for every `(i, j) ∈ inv(σ)`, `N(σ, π, ·)` is holomorphic at `s`.
- `UnitaryIsomorphismStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphism`): the whole
  of (3), holomorphy under the same hypotheses together with bijectivity of every value of
  `N(σ, π, ·)` at `s` as a map from the `K`-finite vectors of `I(π, s)` to those of
  `I(σπ, σs)`.

The cocycle relation and holomorphy are taken for the same field in each case: the proof
of the case `F = ℝ` of the conclusion uses only the cases `F = ℝ` of the hypotheses, and
likewise for `ℂ`.

## Origin

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed pp. 607–608. MW state (1) and (3) on p. 607. On p. 608 they refer for
(1) and for the first assertion of (3) to Shahidi, Compositio Math. 48 (1983), Theorem 3.1;
Shahidi, Amer. J. Math. 106 (1984), Theorem 5.1; and Arthur, J. Funct. Anal. 84 (1989),
Theorem 2.1, which treats archimedean fields. They derive the second assertion of (3),
bijectivity, from the irreducibility of inductions of unitary representations (Bernstein;
for archimedean fields Vogan, Invent. Math. 83 (1986)).

The implication isolates a formal derivation of the bijectivity from (1) and the holomorphy,
which needs the hypothesis on `inv(σ)` only. If `(i, j) ∈ inv(σ⁻¹)` then
`(σ⁻¹ j, σ⁻¹ i) ∈ inv(σ)`, and `(σs)_i - (σs)_j = s_{σ⁻¹ i} - s_{σ⁻¹ j}` has real part zero,
so `σπ`, `σ⁻¹` and `σs` again satisfy the hypotheses of (3). By (1), the composites
`N(σ⁻¹, σπ, σs) N(σ, π, s)` and `N(σ, π, s) N(σ⁻¹, σπ, σs)` are operators of the identity
permutation, which are identities. The same derivation for non-archimedean fields is the
Library's `Langlands.NormalizedIntertwining.UnitaryIsomorphismReductionStatement` (module
`Langlands.Representation.NormalizedIntertwining.HolomorphyReduction`).

## Remarks

- The analytic input is `UnitaryInversionHolomorphyStatement`; Arthur's Theorem 2.1 is the
  archimedean source MW cite for it.
- No hypothesis on the existence of presentations is needed: the operators of the identity
  permutation have the normalized presentation by identity maps, whose unnormalized operator
  is the intertwining integral over the zero-dimensional group `N_1 = {1}`.
- This module states the implication and does not prove it.
