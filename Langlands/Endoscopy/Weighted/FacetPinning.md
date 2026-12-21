# Initial pinned coordinates and matching normalizer corrections

`PinnedData` starts with a connected reductive local group, pinning data
over the separable closure, a `LeviCoordinates` identification with the
prescribed characters and roots, a geometric conjugator $g$ and
`KostantRootMaps` with coefficient one at each simple root. The group,
pinning, torus coordinates and conjugator are retained when passing to a
chart.

Given `Words`, `vector` applies the indicated product of simple lifts
to the indicated pinned simple vector. `Expansion` identifies the common
simple indices with those of the pinning and specifies the split Lie
decomposition after conjugation. `Expansion.chart` is formed using those
vectors. The proof of `Expansion.fromWords` supplies this very indexing
and these root maps, so the vector identities hold by definition.

For initial data on two fields, `Matched` requires matching simple indices,
Galois preservation of both pinnings and equal actions on characters for
realizations of the same tame operator, before conjugation. Its final
condition `PairedProducts` requires that wild inertia fix both conjugators.
For each pair of realizations, the two corrections $g^{-1}\sigma(g)$
must factor as torus times products of simple lifts in corresponding
words. For every character the torus factors must take values in the
respective tame fields with the same valuation and graded term. The words
and torus factors may depend on the pair of realizations.

`WeightFormula` specifies the weight action of a transport for every
such factorization on one side. The pinned Galois action is followed by
the action of the word in the Weyl group. These definitions make no
existence assertion. Galois preservation of the pinning in `Matched`
is specific to this initial construction. The general `Chart.Realizes`
condition uses the conjugated torus and root vectors directly.

The definitions express the normalizer comparison of Waldspurger,
`waldspurger-2009-changement-integrales-ponderees`, §§1.1–1.5, using
character evaluations and the simple representatives of `KostantCorrection`.
The comparison of graded terms keeps the part of a torus translation
seen by the split filtration of `waldspurger-endoscopie-changement-caracteristique-preprint`,
§§2.1–2.3.
