# Pair epsilon factors of isomorphic and of paired real standard modules

Module: `Langlands.Global.RankinSelberg.RealStandardPairEpsilon` (namespace
`Langlands.Global.RankinSelbergGlobal`).

The Library proves that a nonzero intertwiner between irreducible real standard
modules preserves the real pair L-factor denominators
(`realStandardIntertwinerPairL`). It also proves that a nonzero invariant
pairing between two irreducible real standard modules identifies one of them
with the dual blocks of the other for these denominators
(`realStandardPairingPairL`). This module proves the same two facts for the real
pair epsilon factor `realPairEpsilon`, for every additive-character scalar `a`,
Haar scale `c > 0` and `s : ℂ`. In the theory of archimedean local factors this
says that the Rankin–Selberg epsilon factor depends only on the isomorphism
class of the irreducible representation. The pairing statement adds that the
epsilon factor of the contragredient of the irreducible standard module of `ds`
is computed by the dual blocks `ds.map dualBlock`.

## Statements

All modules are the `O(n)`-finite real standard modules `realStandardKFinite n es`
of the Library, with their compact action `realStandardRep n es` and Lie action
`realStandardLie n es`.

- `realStandardIntertwiner_normalize_perm`: let `es` and `es'` have real rank
  `n`, let both standard modules be irreducible, and let `T` be a nonzero
  intertwiner from the module of `es` to the module of `es'`
  (`IsRealStandardIntertwiner`). Then `es.flatMap realBlockNormalize` is a
  permutation of `es'.flatMap realBlockNormalize`.
- `realStandardIntertwinerPairEpsilon`: under the same hypotheses, for every
  real block list `xs`,
  `realPairEpsilon es xs a c hc s = realPairEpsilon es' xs a c hc s` and
  `realPairEpsilon xs es a c hc s = realPairEpsilon xs es' a c hc s`.
- `realStandardPairingPairEpsilon`: let `ds` and `dds` have real rank `n`, let
  both standard modules be irreducible, and let `P` be a nonzero invariant
  pairing between them (`IsRealStandardInvariantPairing n ds dds P`). Then for
  every real block list `xs` the list `dds` and the list
  `ds.map RealLocalJacquet.dualBlock` have the same real pair epsilon factor
  against `xs`, in either slot.

## Proofs

`realStandardIntertwiner_normalize_perm` follows the proof of the Library's
`realStandardIntertwinerPairLReduction`. The kernel of `T` is invariant, so
irreducibility of the source and `T ≠ 0` make `T` injective. The Library's
`realStandardModule_flatMap_normalize` identifies the standard module of a list
with that of its normalization, and
`isIrreducibleGKModule_of_realStandardModule_eq` transfers irreducibility. The
injective intertwiner transports to the normalized lists
(`RealInjectiveIntertwinerExists.of_eq`). The transported map is nonzero
because the source module is nontrivial, and its invariant image is the whole
irreducible target, so it is bijective. The normalized lists have positive
induced weights (`weight_pos_of_mem_flatMap_normalize`) and the same rank
(`realRank_flatMap_normalize`). The Library's positive-weight uniqueness
`realStandardEllipticCartanReduction realStandardEllipticCartanComparison`
then shows that they agree up to permutation.

`realStandardIntertwinerPairEpsilon` applies
`realPairEpsilon_eq_of_normalize_perm` of
`Langlands.LocalFactor.RealPairEpsilonNormalization` to this permutation in
one slot and the identity permutation in the other.

`realStandardPairingPairEpsilon` repeats the construction in the Library's
proof of `realStandardPairingPairLReduction`. The Library's duality theorem
`realStandardDualPairing` gives a nonzero separating invariant pairing `Q`
between the modules of `ds` and of `ds' = ds.map dualBlock`. The induced map
`toKDual Q` from the module of `ds'` to the `K`-finite dual of the module of
`ds` is injective; it is also surjective because the `K`-finite dual of an
irreducible admissible module is irreducible
(`RealContragredient.isIrreducible_kDual`). The resulting isomorphism `E` shows
that the module of `ds'` is irreducible. The composite
`T = E⁻¹ ∘ toKDual P` is a nonzero intertwiner from the module of `dds` to the
module of `ds'`. `realStandardIntertwinerPairEpsilon` applied to `T` gives the
two equalities.

The provenance is internal: the statements are the epsilon analogues of the
Library's pair L-factor invariance theorems, and the proofs combine the
Library's real standard module lemmas with the epsilon normalization identities.
