# Holomorphy of the archimedean normalized intertwining operator for a pair of discrete series

## Statement

`DiscretePairHolomorphyStatement` is the conjunction of
`DiscretePairHolomorphyFor ℝ realParameterSystem` and
`DiscretePairHolomorphyFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its
parameter system `S`, `DiscretePairHolomorphyFor F S` says the following. Let `a ∈ Fˣ`,
let `B` be a block shape of `N` with two blocks, and let `δ_0`, `δ_1` be blocks of `B`
that are irreducible admissible discrete series in the sense of MW §I.3 with parameters
`t_0`, `t_1` (`IsDiscreteSeriesBlock S (δ i) (t i)`). Let `s = (s_0, s_1) ∈ ℂ^2` with
`Re(s_0 - s_1) - (t_0 + t_1) ∉ ℤ`. Then for every `σ ∈ S_2` the normalized operator
`N(σ, δ, ·)` for the additive character `ψ_a` is holomorphic at `s`
(`IsNormalizedHolomorphicAt S a`).

The parameter `t` is MW's: `0` for a unitary character of `ℝ^×`, `m / 2` for the discrete
series of `GL_2(ℝ)` with Harish-Chandra parameter `m`, and `ε ∈ ½ℤ` for the unitary
character `z ↦ (z z̄)^{iα} (z / z̄)^ε` of `ℂ^×` (`discreteParameter` in the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`). The
condition is written for the pairs `i < j` of the two indices, that is, for `(0, 1)`. MW
state the lemma for the transposition; the identity of `S_2`, for which `inv(σ)` is empty
and the intertwining integral is over the trivial group, is included for uniformity.

The blocks, presentations, holomorphy, and the operators `N(σ, π, s)` are those of the
modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.3, printed pp. 610–611 (the parameter `t` of a discrete series), and §I.4,
  Lemma, part (ii), printed p. 611: for archimedean `F` and discrete series `δ`, `δ'` with
  parameters `t`, `t'`, the operator `N(σ, δ ⊗ δ', s)`, `σ` the nontrivial element of
  `S_2`, is holomorphic at `s = (s, s')` if `Re(s - s') - (t + t') ∉ ℤ`. MW's proof,
  printed p. 612, embeds the discrete series in non-unitary principal series, factors the
  intertwining operator into elementary intertwining operators, and applies Olshanskii
  [O], 5.1, which computes the singularities of the unnormalized intertwining operators
  for representations induced from characters, keeping track of the normalizing factors
  (computed precisely in MW §I.7).
- G. Olshanskii, *Intertwining operators and complementary series in the class of
  representations induced from parabolic subgroups of the general linear group over a
  locally compact division algebra*, Math. USSR Sbornik 22 (1974), 217–255, §5.1, as cited
  by MW.

## Remarks

- MW state part (ii) as a much less precise result than the non-archimedean part (i),
  which determines the poles exactly; only holomorphy off the stated set is asserted.
- This module states the property and does not prove it.
