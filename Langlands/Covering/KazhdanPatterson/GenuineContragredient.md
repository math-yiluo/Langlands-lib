# Smooth contragredients with a genuine coefficient action

`GenuineSmoothRep.contragredient` constructs the smooth dual of a
genuine complex representation and gives its coefficient action.
Take a commutative coefficient group `A`, a topological group `G`,
a homomorphism `ι : A →* G`, and a faithful complex character
`ε : FaithfulCoefficientCharacter A`. The input `V` is smooth
and `V.property` gives scalar action by \(\epsilon(a)\) at
\(\iota(a)\). The output uses the same group, topology and
coefficient map, with character `ε.inverse`. The construction
works in independent coefficient, group and carrier universes.

The underlying object is `SmoothRep.contragredient`, on the smooth
linear functionals. Evaluation of \(\iota(a)\ell\) on a vector
\(v\) gives
\[
  (\iota(a)\ell)(v)
  =\ell\bigl(\pi(\iota(a^{-1}))v\bigr)
  =\epsilon(a)^{-1}\ell(v).
\]
Lean uses `map_inv` twice, for \(\iota\) and for \(\epsilon\),
and linearity of the functional. Inversion is injective on
\(\mathbb C^\times\), so `FaithfulCoefficientCharacter.inverse`
is again faithful. The inverse character is the one dictated
by algebraic duality.

For covering groups and their subgroups this implements the
contragredient of §2.1 with the scalar action that defines
genuineness in §4.1. In Proposition 5.2(2), Proposition 7.2
and Theorem 7.5, the contragredient versions of the products and
constituents likewise use the inverse central character.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The
contragredient notation is in §2.1, p. 1044 (PDF p. 4),
and genuineness is specified in §4.1, p. 1063 (PDF p. 23).
The duality formulas use Proposition 5.2(2), p. 1069 (PDF p. 29),
Proposition 7.2, p. 1082 (PDF p. 42), and Theorem 7.5,
p. 1084 (PDF p. 44). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
