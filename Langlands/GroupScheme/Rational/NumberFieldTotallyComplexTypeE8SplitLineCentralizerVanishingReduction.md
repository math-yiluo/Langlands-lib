# Cocycle vanishing for split-line centralizers in quasi-split E₈

`NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReductionStatement` is the
implication

* from `NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement` (over totally
  complex number fields, cocycles of simply connected quasi-split groups of type `E₆` with
  trivial star action on the vertices are trivial on finite Galois field covers)
* and `NumberFieldTotallyComplexTypeE7Statement` (the same for simply connected
  quasi-split groups of type `E₇`)
* to `NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement`: let `K` be a
  totally complex number field, `G` a quasi-split simply connected absolutely
  almost-simple group of type `E₈` over `K`, `ν` a closed copy of `𝔾_m` in `G`, and
  `j : C ⟶ G` a closed subgroup, smooth over `K`, representing the centralizer of `ν`;
  then every cocycle of `C` on a finite Galois field cover `Spec M → Spec K` is trivial.

The module proves the implication
(`numberFieldTotallyComplexTypeE8SplitLineCentralizerVanishing_of_lowerRank`); it does not
prove the two premises.

## Proof

The proof follows the same steps as for type `E₇`.

A quasi-split simply connected group of type `E₈` has a split maximal torus
(`quasiSplitTypeE8Splitting`), hence a split pinning `p` (`splitPinningExistence`).
`TitsIndexData.exists_cartanEquiv_of_splitPinning` carries the `E₈` numbering of the Tits
index to the simple vertices of `p`. The derived subgroup `D` of `C` is representable
(`derivedSubgroupRepresentability`). By `splitLineCentralizerCartanFace`, `C` is connected
reductive with a split maximal torus, `D` is simply connected and has a split pinning
whose simple vertices embed in those of `p`, preserving the Cartan entries and missing at
least one vertex. Composing with the numbering gives a non-surjective embedding in
`Fin 8` compatible with `CartanMatrix.E 8`. Hence every cocycle of `D` on the cover is
trivial by `numberFieldSplitTypeE8CartanFaceVanishingReduction`, which uses the two
premises. Finally `splitReductiveCocycleDerivedReduction` passes from `D` to `C`: the
image of the cocycle in the cocenter, a split torus, is trivial, a trivializing cochain
lifts through the split maximal torus, and the twisted cocycle takes values in `D`.

## Mathematical origin

This is the last step of the proof of Proposition 6.22 in V. Platonov and A. Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed p. 378 (PDF p. 388): the
centralizer `C₀` of the split torus `S` is the almost direct product of `S` and of
`H = [C₀, C₀]`, a simply connected semisimple split group of lower rank with
`H¹(K, H) = 1` by hypothesis, and `C₀/H` is a split torus, so `H¹(K, C₀) = 1`. In the proof of
Theorem 6.29 for type `E₈` the book uses it with the vanishing for the groups of smaller
rank, Theorems 6.4 and 6.6 in the cases proved before `E₈` (printed p. 393, PDF p. 403).
The statement keeps the vanishing for types `E₆` and `E₇` as premises; the types `A` and
`D` are covered by Hasse principles of the Library. The conditional formulation is derived
and is not stated in the book.
