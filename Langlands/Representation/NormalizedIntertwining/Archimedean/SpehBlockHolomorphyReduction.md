# Reduction of MW Proposition I.10 for Speh blocks to Lemma I.8

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphyReduction`.
It states, for `GL_N(ℝ)` and `GL_N(ℂ)`, the implication

`SpehBlockHolomorphyReductionStatement` :
`DiscreteSeriesSegmentDiagramStatement → SegmentQuotientIntertwiningAtPointStatement →
SpehBlockHolomorphyStatement`,

all in the namespace `Langlands.NormalizedIntertwining.Archimedean`. The module states the
implication and does not prove it.

The conclusion `SpehBlockHolomorphyStatement` (module `Archimedean.SpehBlockHolomorphy`) is the
Proposition of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
§I.10, printed p. 639, when every block `J_k` is a Speh representation `J(δ_k, -c_k/2, c_k/2)`
with a discrete series `δ_k` (so `e(J_k) = 1`): if `Re(t_k - t_l) > -1` for all `k < l`, then
for every `σ` the normalized operator `N(σ, J, ·)` is holomorphic at `t` and its values there
are nonzero.

The premises are the two inputs of MW's proof on printed p. 639:

- `DiscreteSeriesSegmentDiagramStatement` (module `Archimedean.GenericSegmentInputs`; MW §I.8,
  Lemma (ii), printed pp. 633–634, with hypothesis (P) obtained from the conditions (a) and (c)
  as on p. 639): for discrete series `π_i`, segment quotients `J_i` at real positions `x_i`, and
  permutations `σ, w'` with (a) `Re(λ'(s)_i - λ'(s)_j) > -1` for `i < j`, (b) `σ` increasing on
  each segment and (c) `Re(μ(s)_i - μ(s)_j) > -1` for `i < j`, the restricted operator `N_σ` is
  holomorphic at `s` with nonzero value.
- `SegmentQuotientIntertwiningAtPointStatement` (module
  `Archimedean.SegmentQuotientIntertwining`; MW §I.10, printed p. 639: "`N(σ', J, ·)` n'est
  autre que l'opérateur `N_{σ'}(·)`", where `σ' ∈ S_m` is read in `N_{σ'}` as the permutation
  of the segment factors moving each segment whole): where `N_σ` is holomorphic, so is
  `N(τ, J, ·)` for the permutation `σ` moving whole segments by `τ`, and the values agree up to
  a bijective map of `I(J, s)` and an injective map of the targets.

MW's argument on p. 639 is why the implication holds. For Speh blocks the positions are
`x_k = -c_k/2`, so that `μ(t) = t` and MW's centred `J(δ_k, -c_k/2, c_k/2)` at `t_k` is the
segment quotient of the lemma. Condition (a) holds for a permutation `w'` that sorts the real
parts of `λ(t)` decreasingly, (b) holds for the permutation `σ` moving whole segments by `τ`,
and (c) is the hypothesis `Re(t_k - t_l) > -1` for `k < l`. Lemma I.8 (ii) then makes `N_σ`
holomorphic at `t` with nonzero value, and the identification carries both properties to
`N(τ, J, ·)`. Neither premise is the general case of Proposition I.10
(`UnitaryHolomorphyStatement` in `Archimedean.UnitaryHolomorphy`) or the Proposition of §I.11
(`SegmentDiagramStatement` in `Archimedean.SegmentDiagram`), which Mœglin and Waldspurger prove
after, and using, Proposition I.10.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.8, printed pp. 633–634, and §I.10, printed p. 639
  (`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed page − 603).
