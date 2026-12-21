# Chamber indexing and face weights for the local Lie integral

This module derives an incidence-preserving indexing for the local
weight in Halleck-Dubé, *The weighted fundamental lemma for non-split
groups*, arXiv:2611.26750v1, §16.1, p. 150, and applies it to the face
weights in `WeightProjection`.

For a local Levi `C`, `chartVector` chooses a cocharacter presenting
each rational chart. Its zero roots are exactly the Levi indices, so
its positive relative roots form a chamber. By `parabolic_le_iff_positive`,
the subgroup of the chart is contained in the parabolic of another
direction exactly when its chamber contains the positive roots of that
direction. In particular equality of positive sets detects equality of
subgroups. Distinctness of charts proves injectivity. For surjectivity,
`InvariantCut.parabolics_iff` gives an invariant integral functional for
the chamber. The common torus realizes it by `direction_bijective`, and
`exists_chart` supplies the rational chart. Inverting this bijection gives
`LocalLevi.chamberEquiv`.

`LocalLieFamily.localBlock` uses this equivalence to index the actual
Iwasawa heights by relative chambers. `localBlock_value` applies
`block_value` to recover the local Lie class sum with its given measures.

Each face is the positive set of a rational cocharacter $\nu$ whose zero
set contains the Levi roots (`exists_face_vector`). `faceEquiv` restricts
the chamber equivalence to the charts contained in $P(\nu)$.
`leviFaceWeight_eq` projects away from the flat of the zero roots of
$\nu$ and identifies the projected range via `faceEquiv` and
`chamberHeight_apply`. The result is `faceWeight`, the projected volume
of the negative lifted heights over those rational charts. This is an
identity of weights at a group element. The descent of the corresponding
integral to the centralizer of $\nu$ requires a further integration
argument.
