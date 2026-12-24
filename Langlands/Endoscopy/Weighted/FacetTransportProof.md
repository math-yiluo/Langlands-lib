# A common transport for matched word expansions

This module reduces `PinnedTransportStatement` (stated in
`Langlands.Endoscopy.Weighted.FacetInitial`) to two auxiliary statements:

* `PinnedWordSignStatement` (`Langlands.Endoscopy.Weighted.PinnedWordSign`),
  the integral sign comparison of word images of pinned root vectors;
* `PinnedLiftGaloisStatement` (`Langlands.Endoscopy.Weighted.PinnedLiftGalois`),
  the Galois transport of pinned simple lifts, in both universes.

The reduction is `pinnedTransport_of`. It also uses the bound
`WaldspurgerGood N (ringChar k)` with `Module.finrank ℤ D.X ≤ N`, only to make
the order of the Weyl group invertible.

## Setting

`C : PinnedData R P` and `E : PinnedData R Q` are pinned data over
nonarchimedean local fields `F` and `F'` with the same finite residue field
`k`, and `b` is a bijection of their simple roots with `C.Matched E b`. The
fields of `Matched` are the following. `index`: matched simple roots have the
same ambient index in the common datum `D`. `pinned`, `pinned'`: Galois
preserves both pinnings. `action`: Galois elements realizing one tame operator
act alike on the common characters. `products`: the normalizer corrections
$g^{-1}\sigma(g)$ on both sides are a torus point times words of simple lifts,
with the same word up to `b` and with torus values of the same graded terms.
`e : C.Expansion w` and `e' : E.Expansion w` are expansions in the same words
`w`, with `e'.b = e.b.trans b`. The goal is one `Transport R k` realized by both
charts.

## Coordinates and the Weyl order

* `simpleWord_transport` and `pairing_transport`: two Levi coordinate systems
  with matching simple indices carry corresponding simple words to the same
  automorphism of `D.X`, and their Cartan integers agree. Both follow from
  `LeviCoordinates.reflection` (with `symm_simpleWord_cons`).
* `ringChar_dvd_of_natCast` and `weyl_isUnit_of_good`: an integer vanishing in
  `F` is divisible by the residue characteristic. Under the Waldspurger bound,
  the residue characteristic does not divide the order of the Weyl group of
  `D.datum`, which acts faithfully on a lattice of rank at most `N`
  (`not_dvd_card_of_lattice`). The order of the Weyl group of the pinning
  divides it (`LeviCoordinates.weyl_dvd`), so this order is a unit in the
  separable closure.

## Independence of the realizing Galois element

* `mem_fixing_of_realizedBy`: two elements realizing the same tame operator
  differ by an element fixing the tame field. Hence `smul_eq_of_realizedBy`
  and `cocycle_eq_of_realizedBy`: by the first clause of `PairedProducts`,
  they have the same action on `C.g` and the same correction.
* `exists_operator_of_fixes`: the elements fixing the tame field realize one
  common tame operator.
* `Matched.weight_eq`, `weight_eq'`, `weight_trivial`, `weight_trivial'`: by
  `Matched.action`, elements realizing one tame operator act alike on
  characters, and elements fixing the tame field act trivially.
* `simplePerm_congr` and `simplePerm_of_trivial`: the induced permutation of
  simple roots depends only on the action on characters.

## Corrections

For $\sigma$ and a list $l$ of simple roots, `correctionAut` is the
automorphism $s_l\circ\sigma$ of the root datum. `correctionWeight` and
`correctionIndex` are its actions on `D.X` and on `R` in the common
coordinates. `correctionWeight_apply`, `correctionWeight_eq` and
`correctionWeight_root` record its values.

* `word_root`: the word of an expansion carries the pinned simple root at its
  start to the Levi weight of the expanded root. The word vector lies in both
  weight spaces (`PinnedWord.word_mem` and `Expansion.mem`) and is nonzero, so
  the weights agree (`PinnedWord.eq_of_mem_weightSpace`).
* `sign_condition`: the transported word $l\cdot\sigma(w_a)$ sends the
  transported simple root to the root `correctionIndex σ l a`. This follows
  from `word_root` and `PinnedWord.weightEquiv_simpleWord`.
* `tame_root`: an element fixing the tame field fixes the root vectors of an
  expansion. It fixes `C.g`, so its correction is the identity, factored with
  the unit torus point and the empty word. Its simple permutation is trivial,
  and `root_transport` applies with $\varepsilon=1$.

## One chart

`realizes_of` proves `e.chart.Realizes t` for a transport `t` from a choice of
realizing elements $\sigma_0(\tau)$ with corrections
$z(\tau)\cdot n_{l(\tau)}$. It requires that `t.weight τ` is the character
action of the correction, and that the transported word vectors are scalar
multiples $\varepsilon$ of the word vectors at `t.index τ a`, the multiplier
$\chi_{t.index\,\tau\,a}(z(\tau))\,\varepsilon$ lying in the graded piece
`t.shift τ a` with residue `t.residue τ a`. The four clauses of `Realizes`
come from `torus_transport`, `toral_transport` and `root_transport` of
`Langlands.Endoscopy.Weighted.PinnedSideTransport` and from `tame_root`. For
an arbitrary realizing element $\sigma$, the correction and the simple
permutation agree with those of $\sigma_0(\tau)$ (`cocycle_eq_of_realizedBy`,
`simplePerm_congr`).

## Both charts

* `Matched.simplePerm_eq` and `Matched.weight_transport`: matched realizing
  elements permute matched simple roots alike, and the correction of `C` with
  word $l$ has the same character action as the correction of `E` with word
  $b(l)$ (from `Matched.action`, `Matched.index` and `simpleWord_transport`).
* `Matched.sign_pair`: there is one $\varepsilon\in\{\pm1\}$ such that the
  transported word vectors of both groups are $\varepsilon$ times their word
  vectors at `correctionIndex σ l a`. This is `PinnedWordSignStatement`
  applied to the two transported words. `sign_condition` and `word_root` give
  its root hypothesis, and `pairing_transport` gives its Cartan hypothesis.
  Its field hypotheses hold in separable closures, which are infinite
  (`exists_ne_zero_one_add_ne_zero`).
* `exists_graded_pair`: two tame values with the same graded term, multiplied
  by the same sign, lie in a common graded piece with a common nonzero
  residue.
* `Matched.joint_root` combines `sign_pair` with the graded-term clause of
  `PairedProducts` and `exists_graded_pair`.
* `Matched.transport_of_sign` chooses realizing elements on both sides
  (`exists_realizedBy`) and the factorizations of `PairedProducts`. It defines
  the transport by `correctionWeight`, `correctionIndex` and the common graded
  pieces and residues of `joint_root`. Then it applies `realizes_of` to `C` and
  to `E`.

## Mathematical origin

The construction follows the normalizer action in Waldspurger,
`waldspurger-2009-changement-integrales-ponderees`, §§1.1–1.5. The products
on both sides are written in the same simple lifts, the torus factors give the
graded terms, and the signs of the simple lifts on root vectors are compared
through integral data.
