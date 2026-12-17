# Reduction of the archimedean holomorphy for unitary blocks to Speh blocks

## Results

- `flattened_parameter_bound`: let `C_i` be block shapes of the blocks of `B`, `v_{i,k}`
  real numbers, `ε ∈ ℝ` and `s ∈ ℂ^m` with `Re(s_i - s_j) > -ε` for all `i < j`,
  `|v_{i,k}| < 1/2` and `ε ≤ 1 - 2|v_{i,k}|` for all `i, k`. Then the flattened parameter
  `s'`, equal to `s_i + v_{i,k}` at the block `(i, k)` of `B.flatten C`, satisfies
  `Re(s'_k - s'_l) > -1` for all `k < l`.
- `unitaryHolomorphyFor_of_spehBlock_refinement`: for `F = ℝ` or `ℂ` with its parameter
  system `S`, `SpehBlockHolomorphyFor F S` and `RefinementHolomorphyFor F S` imply
  `UnitaryHolomorphyFor F S`.
- `unitaryHolomorphyStatement_of_spehBlock_refinement`: `SpehBlockHolomorphyStatement` and
  `RefinementHolomorphyStatement` imply `UnitaryHolomorphyStatement` (MW Proposition I.10
  for `F = ℝ` and `ℂ`).

The statements are those of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphy`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphy` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphy`.

## Proof

`flattened_parameter_bound`. Write `k = (i, p)` and `l = (j, q)` through
`B.flattenBlockEquiv C`. By `flattenBlockEquiv_lt_iff`, `k < l` means `i < j`, or `i = j`
and `p < q`. In the first case `Re(s_i - s_j) > -ε` and
`v_{i,p} - v_{j,q} ≥ -|v_{i,p}| - |v_{j,q}| ≥ ε - 1`, since `|v| ≤ (1 - ε)/2` for both;
so `Re(s'_k - s'_l) > -1`. In the second case `Re(s'_k - s'_l) = v_{i,p} - v_{i,q}`, and
`|v| < 1/2` for both gives `v_{i,p} - v_{i,q} > -1`. The proof is by `linarith` in both
cases.

`unitaryHolomorphyFor_of_spehBlock_refinement`. Given the hypotheses of
`UnitaryHolomorphyFor F S`, choose for every block `π_j` its presentation
`π_j ≅ J_{j,1}[v_{j,1}] × ⋯ × J_{j,q_j}[v_{j,q_j}]` by segment quotients. Every `J_{j,l}`
is irreducible and admissible, the first clause of `IsSegmentQuotient`. Apply
`RefinementHolomorphyFor F S` to the blocks `π_j` (irreducible and admissible by
hypothesis), the shapes, the pieces `J_{j,l}` and the exponents `v_{j,l}`. Its hypothesis
asks, for every permutation `σ'` of the flattened blocks, holomorphy and nonvanishing of
`N(σ', J', ·)` at the flattened parameter `s'`. This is `SpehBlockHolomorphyFor F S` for
the flattened blocks `J'`: each is a Speh representation of a discrete series by the
presentation, and `Re(s'_k - s'_l) > -1` for `k < l` by `flattened_parameter_bound`. The
unitarizability of the `π_j` is not used.

`unitaryHolomorphyStatement_of_spehBlock_refinement` applies the previous theorem to
`F = ℝ` and to `F = ℂ`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, proof of the Proposition, printed p. 639: MW concatenate the presentations
  of the `π_j` by Speh pieces `J(δ_i, -b_i, b_i)[v_i]` and reduce the behaviour of
  `N(σ, π, ·)` at `s` to that of an operator on the pieces, which they treat by
  Lemma I.8. The bound of `flattened_parameter_bound` is MW's verification, p. 639, last
  paragraph, to p. 640, that the pieces satisfy the hypothesis needed there.
