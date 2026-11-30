# Cartan components of the cubic parabolic intersection in type E₈

Module: `Langlands.GroupScheme.Rational.TypeE8CubicSplitFactorDichotomy`.

## Statement

`TypeE8CubicSplitFactorDichotomyStatement` has the hypotheses of
`TypeE8CubicSplitLargeSubgroupStatement`: an anisotropic, simply connected,
affine, locally finite-type group `G` over a field `k` of characteristic
zero, a Galois extension `K/k` of degree 3, and a split pinning of `G_K`
numbered by `CartanMatrix.E 8`. It asserts one of two alternatives.

1. There are a finite separable extension `L/k` and an affine, locally
   finite-type group `Q` over `L` with Tits index data `dQ`. The group `Q` is
   simply connected, absolutely almost simple and anisotropic, with at most
   seven vertices. Its Cartan matrix is not `CartanMatrix.A n` for any `n`
   and is not `CartanMatrix.E 7`.
2. There is a semisimple anisotropic closed subgroup `A` of `G` of Lie
   dimension at least 133. Its base change `A_K` has a closed embedding into a
   simply connected group `D` over `K` of Lie dimension 133 which has a split
   pinning numbered by `CartanMatrix.E 7`.

`typeE8CubicSplitFactorDichotomy` proves the statement.

## Origin

The dichotomy refines the proof of Lemma 6.32 in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 380–381
(PDF pp. 390–391). There the absolutely simple components of the semisimple
part `H` of the intersection `C` are shown not all to be of type A; for E₈
the source uses the inequality (6.56) with `l ≤ 7`. It concludes that `G`
contains a semisimple subgroup of a type other than a product of type-A
factors. The conclusion for E₈ in the proof of Theorem 6.29 (printed
pp. 381–382) treats that subgroup by the theorems in lower rank. The second
alternative here separates the case of a component of type E₇, which
`NumberFieldTotallyComplexTypeE8E7LeviIsotropy` treats by the cubic E₇
argument instead of a general E₇ isotropy theorem. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory`
(SHA-256 `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

## Proof

`typeE8CubicSplitFactorDichotomy` starts from the subgroup `H` of
`typeE8CubicSplitLargeSubgroup`, its derived subgroup `A` and the closed
embedding of `A_K` into the E₇ derived Levi `D`. It base changes these
groups to one separable closure `E` of `k`. There `H_E` has a split pinning,
and `A` has actual Tits index data whose pinning is split over `E`. The
closed embedding of `A_E` into `D_E`, whose torus has dimension 7, bounds the
rank of `A` by seven. The closed embedding of `H_E` into `G_E` bounds the
torus of `H_E` by eight.

The proof replaces the inequality (6.56) of the source by a count of roots.
If every Cartan component of `A` had type A, then
`card_root_le_of_typeA_components` would give `A` at most `7 · 8 = 56`
roots. The base change `A_E` is the derived subgroup of `H_E` and has the
same roots as `H_E`, so `H` would have dimension at most `8 + 56 = 64`, below
the lower bound 77.

A component outside type A gives, by the actual factor theorem
`semisimpleTitsComponentFactor`, an anisotropic simply connected absolutely
almost-simple factor over a finite separable extension with the same Cartan
entries. If its Cartan matrix is not E₇, the first alternative holds. If it
is E₇, its seven vertices exhaust the base of `A`. The resulting numbering
gives 126 roots, counted with `E7Casimir`. The maximal torus has dimension at
least seven, so `A` has dimension at least 133, and the second alternative
holds with the embedding into `D` kept from the large-subgroup theorem. The
group `A` is anisotropic because it is a closed subgroup of `G`.
