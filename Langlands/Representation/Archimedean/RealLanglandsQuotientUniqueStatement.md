# Uniqueness of the Langlands quotient data of `GL_n(ℝ)`

`Langlands.Archimedean.RealLanglandsQuotientUniqueStatement` is the uniqueness half of
the Langlands classification of irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-modules, stated
for the Library's real standard modules `realStandardModule n ds`.

## Statement

Let `(ρ, π)` be a `(𝔤𝔩_n(ℝ), O(n))`-module (`IsRealGKModule`) on a complex vector space
`V` that is irreducible (`IsIrreducibleGKModule`) and admissible (`IsAdmissibleGKModule`).
Let `ds` and `es` be lists of real blocks (`RealBlock`: characters `sgn^ε |·|^t` of
`GL_1(ℝ)` and blocks of `GL_2(ℝ)` induced from characters `(z/|z|)^m |z|^{2t}` of `ℂ^×`)
such that

- both lists have total rank `n` (`realRank`);
- both lists are in Langlands order (`IsRealLanglandsOrdered`): the real parts `Re t` of
  the block exponents do not increase along the list;
- every induced block of either list has strictly positive weight `m`.

Suppose that there are nonzero linear maps `A` and `B` from the `O(n)`-finite functions of
`realStandardModule n ds` and of `realStandardModule n es` to `V` that are
`(𝔤, K)`-intertwiners (`IsRealStandardIntertwiner`: they carry right translation by
`O(n)` to `ρ` and the right derivative along every real matrix `X` to `π(1 ⊗ X)`). Then
`ds` is a permutation of `es`.

`realStandardModule n ds` consists of the functions of the principal series of `GL_n(ℝ)`
attached to the position characters of `ds` whose Fourier coefficients of weight `|k| < |m|`
along the rotations in the two coordinates of every induced block of weight `m` vanish; it
is the Library's realization of the standard module induced from the blocks.

The statement quantifies over the universe `uV` of `V`. Its hypotheses on `ds` (rank,
order, positive weights, a nonzero intertwiner) are those of `IsRealLanglandsParameter`,
the parameter relation of `realParameterSystem`, for the `O(n)`-finite functions of a
block of `GL_n(ℝ)`.

## Source

- Knapp, *Local Langlands Correspondence: The Archimedean Case* (source
  `knapp-1994-archimedean-llc`), Theorem 1, p. 400: when the data `(σ_1, …, σ_r)` satisfy
  (2.5), (a) the induced representation `I(σ_1, …, σ_r)` has a unique irreducible quotient
  `J(σ_1, …, σ_r)`, and (c) two such quotients are infinitesimally equivalent if and only
  if the data agree up to a permutation. The building blocks are `1 ⊗ |·|^t`,
  `sgn ⊗ |·|^t` and `D_l ⊗ |det(·)|^t` of (2.2), p. 400. In (3.3), p. 402, Knapp takes the
  integer `l = μ - ν` of an irreducible two-dimensional representation of the Weil group of
  `ℝ` to be positive (the representations for `l` and `-l` are equivalent, and those with
  `μ = ν` are reducible); the positive weights of the induced blocks are this convention.
  Theorem 2, p. 403, states the resulting bijection with the semisimple `n`-dimensional
  representations of the Weil group of `ℝ`.
- Mœglin, *Representations of GL(n) over the real field* (source
  `bailey-knapp-1997-pspm61`), Theorem 10a, p. 164: (i) for positive data the induced
  module has a unique irreducible quotient `J(χ)`, and (ii) every irreducible
  `(𝔤, O(n))`-module is some `J(χ)`, with `χ` unique up to permuting indices with equal
  real exponents. The discrete series there have parameter `p_j ∈ {1, 2, 3, …}`.
- Badulescu–Renard, *Unitary dual of GL(n) at archimedean places and global
  Jacquet–Langlands correspondence* (source `badulescu-renard-2010-unitary-dual`),
  Theorem 3.3 (i), (iii), pp. 1124–1125: for data in standard order the product
  `d_1 × ⋯ × d_l` has a unique irreducible quotient `Lg(d)`, and `d ↦ Lg(d)` is a bijection
  from the multisets of essentially square integrable representations onto the
  irreducible representations.

Knapp's condition (2.5) is printed with factors `n_j⁻¹` (`n_j ∈ {1, 2}` the block sizes);
`IsRealLanglandsOrdered` is the closed positive chamber `Re t_1 ≥ ⋯ ≥ Re t_r` of the upper
triangular parabolic subgroup, as explained, with the reason for the correction, in the
Markdown of `Langlands.Representation.Archimedean.RealGenericParameterReduction`. Mœglin's
positivity condition and Badulescu–Renard's standard order are this chamber condition.

## Derivation from the sources

A nonzero intertwiner from a standard module into the irreducible module `(ρ, π)` is
surjective, so `(ρ, π)` is an irreducible quotient of both standard modules. By
Theorem 1(a) it is the Langlands quotient of the data `ds` and of the data `es`, and by
Theorem 1(c) the two lists agree up to the order of the blocks. Blocks with equal real
exponents can occur in either order in a list in Langlands order, so the conclusion is a
permutation and not an equality. The positive weights make the presentation of each
`GL_2(ℝ)` block unique, so that agreement of the representations becomes agreement of the
lists.

This file states the proposition and does not prove it.
