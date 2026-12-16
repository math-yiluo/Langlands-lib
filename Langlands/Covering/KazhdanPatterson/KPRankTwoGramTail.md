# Tails of the convolved Weyl pairings

`WeylTail` requires `HasLineTail` for all four coefficients on the
diagonal. `WeylTail.of_mixed` takes the cutoffs of two self pairings and
three Cauchy–Schwarz inequalities, one for each self pairing and one for
the mixed pairing. Equality of the two equal-sign diagonals in each
self pairing gives the domination needed by `WeylCutoff.tail`. Adding
the resulting majorants bounds every mixed coefficient. In particular,
`WeylTail.numerator` reduces the pole hypotheses to `PoleLocal` for a
family with a `WeylCutoff`.

`ExactPairings.weylCutoff_tail` treats two test convolutions of the same
Eisenstein basis with standard expansions and a square-integrable Levi
chart. It uses `ExactPairings.weylCutoff` three times. The sign labels
agree by `weylIndex_unique`, so that `weylGram_bound` applies with the
same indices in all three pairings. The mixed cutoff consequently has
integrable tails in the real coordinate of the relative line. This
argument gives no estimate on first differences at zero.
