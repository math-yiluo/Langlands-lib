# Proof: the clique Euler characteristic of the orbits of a contracting automorphism

This module proves `Langlands.Combinatorics.orbitCliqueEulerCharacteristic :
OrbitCliqueEulerCharacteristicStatement.{u}`, the statement of
`Langlands.Combinatorics.OrbitCliqueEulerCharacteristicStatement`. The argument is the cone
argument of block (ii) of the note
`notes/harmonic-analysis/inner-form-identity-germ-euler-poincare.md`, written for an abstract
nonempty join-semilattice `P` with an order automorphism `σ` such that `σ x < x` for all `x` and every
`x` has a power `σ^k x` (`k : ℕ`) below every `y`.

## Alternating clique sums

`cliqueSum adj W` is `∑ (-1)^(|S| - 1)` over the nonempty sets `S ⊆ W` of pairwise related
elements of a finite type; `cliqueEulerCharacteristic_eq_cliqueSum` identifies the clique Euler
characteristic with `cliqueSum adj univ`, and `cliqueSum_singleton` gives `1` on a singleton.

`cliqueSum_erase_of_dominated` is the dominated-vertex lemma. For a symmetric relation, let
`v ≠ w` be related elements of `W` such that every element of `W` other than `v` and `w` that is
related to `v` is related to `w`. Then `cliqueSum adj W = cliqueSum adj (W.erase v)`. The
difference of the two sums is the sum over the cliques of `W` through `v`, and the involution
that adds `w` to such a clique or removes it pairs off these cliques with opposite signs
(`Finset.sum_involution`).

## Powers of `σ`

Integer powers are taken in the group of order automorphisms. `zpow_le_self`, `zpow_lt_self`
and `zpow_anti` say that `σ^k x ≤ x` for `k ≥ 0`, `σ^k x < x` for `k > 0`, and `k ↦ σ^k x` is
antitone. `zpow_le_sigma` gives `σ^k L ≤ σ M` from `L ≤ M` and `k ≥ 1`.

## Orbits and normalized representatives

For orbits, `mk_zpow` and `exists_zpow_of_mk_eq` describe equality of orbits. `orbitAdjacent_symm`
proves that `OrbitAdjacent σ` is symmetric (replace representatives `y < x`, `σ x < y` by
`σ x < y`, `σ y < σ x`). `exists_rep_of_orbitAdjacent` proves that an orbit adjacent to the orbit
of `L` has a representative `y` with `σ L < y < L`.

Fix `M ∈ P`. An element `L` is normalized (`IsNormalized σ M L`) when `L ≤ M` and `L ≰ σ M`.
Every orbit contains a normalized element (`exists_isNormalized`: take the least integer `k` with
`σ^k x ≤ M`, which exists because `σ^j M ≤ x` for some `j`). It contains only one
(`isNormalized_unique`). `normRep` chooses it. The depth `depth L` is the least `j : ℕ` with
`σ^j M ≤ L`, and `orbitDepth` is the depth of the normalized representative. An orbit of depth
`0` is the orbit of `M` (`eq_of_orbitDepth_eq_zero`).

## The removal

`cliqueSum_eq_one_of_invariant` proves `cliqueSum (OrbitAdjacent σ) W = 1` by strong induction on
`W`. The invariant `RemovalInvariant` asks that `W` be nonempty and contain every orbit of
smaller depth than some element of `W`. If every element of `W` has depth `0`, then
`W = {[M]}`. Otherwise let `D ≥ 1` be the largest depth on `W`. Choose `v = [L] ∈ W` of depth
`D` whose normalized representative `L` is maximal among those of the elements of depth `D`
(`Finset.exists_maximalFor`). Put `A = L ⊔ σ^(D-1) M`. Then:

- `A` is normalized, has depth at most `D - 1`, and satisfies `σ A < L < A`, so `w = [A]` lies
  in `W`, differs from `v`, and is adjacent to `v`;
- an orbit `u ∈ W` adjacent to `v`, other than `v` and `w`, has a representative `y` with
  `σ L < y < L`. Write `y = σ^i N` with `N` the normalized representative of `u`. The case
  `i < 0` contradicts `N ≰ σ M`, and the case `i ≥ 2` contradicts `L ≰ σ M`. If `i = 0`, then
  `N` has depth `D` and `σ A < N < A`. If `i = 1`, then `L < N`, the maximality of `L` gives
  `N` depth below `D`, so `A < N` and `σ N < A`. In each case `u` is adjacent to `w`.

The dominated-vertex lemma removes `v`, and `W.erase v` satisfies the invariant.

The theorem applies this to `W = univ`, which satisfies the invariant because `P` is nonempty.
