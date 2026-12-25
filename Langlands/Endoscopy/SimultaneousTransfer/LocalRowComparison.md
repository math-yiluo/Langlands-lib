# Comparison of all occurrences of a local pair

`localRowComparison` proves `LocalRowComparisonStatement` from
[the local diagram](LocalDiagram.md). Take a nonarchimedean local field
of characteristic zero, `RowLaws`, a `LocalFamily` satisfying
`LocalFamily.Compatible`, a `Grading`, and individual transfers on the
proper pairs (`LowerExists`). The theorem says that the normalized rows
`rows` of the family satisfy the three clauses of `Layers.RowComparison`
from [Comparison](Comparison.md) for the layers built by `layers`.

## Source

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11, pp. 95–96 (`moeglin-waldspurger-2016-twisted-stabilization-1`).
The space \(I\mathcal{E}_+(\tilde G(F),\omega)\) is cut out by three
conditions:

1. invariance under \(\mathrm{Aut}(\tilde M, M')\);
2. compatibility with restriction to a relevant Levi;
3. vanishing on a Levi that is not relevant.

On p. 96 the authors note that the transfer map (4) takes values in
\(I\mathcal{E}_+(\tilde G(F),\omega)\) "par construction et d'après
2.6". The proof of Proposition I.4.11(i) for nonarchimedean \(F\)
(I.4.12) uses this. The three clauses of `Layers.RowComparison` are the
corresponding identities between regular orbital rows. They are the
`top` clause (symmetries of an elliptic coordinate), the `relevant`
clause (restriction to a proper pair, after any change of
identification at that pair) and the `irrelevant` clause (empty
restriction).

## The Lean proof

The proof applies the three lemmas `LocalMatching.top`,
`LocalMatching.relevant` and `LocalMatching.irrelevant` of the local
diagram. It gives each lemma the matching clause of `Compatible`.

* **Top clause.** An operator in `(Z.sym (Z.top e)).group` is by
  definition `c.action` for some member `c` of the symmetries.
  `Compatible.top` gives `Transition.Normalization` for `c`, and
  `LocalMatching.top` gives the row identity with the identity map on
  the source.
* **Relevant clause.** Fix a proper pair \(i\) with label \(p\). The
  rows of `Z.lower p i hi` serve as witness rows. `LocalMatching.isTransfer`
  shows that the chosen transfer `(Z.lower p i hi).transfer`, which is
  the one `layers` uses, is a transfer for these rows. The rows are
  fixed before any occurrence of \(i\) is considered. Therefore the
  same lower rows serve every occurrence and every change of
  identification. Now let `Z.pair e r = i` be an occurrence. The proof
  substitutes this equality, which removes the cast `eq ▸` in the
  statement. It writes the given operator as `c.action` for a member
  `c`. `Compatible.action` then provides a conjugator `g` and a
  permutation `k` satisfying `LeviMatching.PairAction`.
  `LocalMatching.relevant` with `Compatible.relevant` gives the row
  identity for the constant term map of \(p\) and the composite of the
  operator with the restriction.
* **Irrelevant clause.** `Compatible.irrelevant` says that the rational
  matching sets are empty on the common regular locus.
  `LocalMatching.irrelevant` turns this into `EmptyRestriction`.

The hypotheses in `RowLaws` (descent, norm class uniqueness, rational
class descent, centralizer and discriminant identities, and density)
reach the proof only through these three lemmas. The individual
transfer of tests on the elliptic coordinates (`TopExists`) is not
used.
