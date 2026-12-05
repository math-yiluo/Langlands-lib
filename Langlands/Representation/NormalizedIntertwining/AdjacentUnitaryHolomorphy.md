# Holomorphy of normalized intertwining operators of adjacent transpositions on the unitary axis

## Statement

`AdjacentUnitaryHolomorphyStatement` says the following. Let `π_1, …, π_m` be irreducible,
admissible and unitarizable smooth representations of the blocks of a block shape `B` of
`GL_N(F)`, let `i`, `j` be adjacent indices (`j = i + 1`), and let `s ∈ ℂ^m` with
`Re(s_i - s_j) = 0`. Then the normalized intertwining operator `N((i j), π, ·)` of the
transposition `(i j)` (`Equiv.swap i j`), which exchanges the blocks `i` and `j`, is
holomorphic at `s` (`IsNormalizedHolomorphicAt`): some normalized presentation of it has a
denominator that does not vanish at `s`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. Unitarizability is
the Library's `IsUnitarizable` (an invariant positive definite Hermitian form). Normalized
presentations, holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

The inversion set `inv((i j)) = {(a, b) : a < b, (i j) b < (i j) a}` of the transposition
of two adjacent indices is `{(i, j)}`. So the hypothesis `Re(s_i - s_j) = 0` is exactly MW's
hypothesis `Re(s_a - s_b) = 0` for all `(a, b) ∈ inv(σ)` for `σ = (i j)`, and the normalizing
factor `r((i j), π, s)` is the single factor of the pair `(π_i, π_j)`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (3), printed p. 607: if every `π_i` is unitary and
  `Re(s_i - s_j) = 0` for all `(i, j) ∈ inv(σ)`, then `N(σ, π, ·)` is holomorphic at `s`
  and `N(σ, π, s)` is an isomorphism. On printed p. 608 MW refer for the first assertion
  (holomorphy) to [Sh 1] Theorem 3.1, [Sh 2] Theorem 5.1 and [A, 2] Theorem 2.1, listed
  below.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295, §3, Theorem 3.1, printed p. 289: for an irreducible
  unitary generic representation `π` of the Levi subgroup and the unitary axis (`v = 0`),
  the normalized operators satisfy `𝒜(w(π), w⁻¹) 𝒜(π, w) = 1` and are unitary. The
  normalizing factor is a product of factors attached to the exchanges of adjacent blocks
  in a decomposition of `w`, independent of the decomposition (Lemma 3.1, printed p. 288).
- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111, Theorem 5.1, printed p. 103.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct.
  Anal. 84 (1989), 19–84, Theorem 2.1, printed pp. 28–29.

## Differences from the sources

- MW's (3) is stated for every permutation `σ`. The statement here is the case where `σ` is
  the transposition of two adjacent blocks, the rank-one case: MW's proof of (2) on printed
  p. 608 decomposes `N(σ, π, ·)` into operators of such elementary symmetries.
- Only the first assertion of (3), holomorphy, is stated; the second, that the value is an
  isomorphism, is not.
- MW work over any local field; here `F` is a `p`-adic field.
- The hypothesis is made on all blocks, as in MW's (3), although only the two exchanged
  blocks enter the operator.

## Remarks

- The general case of (3) is `UnitaryIsomorphismStatement` in the module
  `Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphism`.
- This module states the property and does not prove it.
