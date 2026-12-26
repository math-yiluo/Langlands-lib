# Transport of the scalar relation through a degree restriction

The theorem `starBounded` proves `StarBoundedStatement`, with the same
universe parameters. The restriction is a bookkeeping step for the
induction range of AGIKMS, arXiv:2410.13504v3, Hypotheses 1.10.4 and 5.1.1
and §7.

For a key of degree at most $N$, the balance formula for a Levi
presentation bounds the residual degree by the ambient degree, hence by
$N$ (`StarBounded.residual_le`). On each of these keys the projection from
the subtype of occurrences is an equivalence (`StarBounded.occ`). The same
holds on residual occurrences marked by a summand, since marking depends
only on the label (`StarBounded.marked`). Compose these equivalences with
the given correspondence to restrict or restore the induction data
(`StarBounded.restrictCounts`, `StarBounded.restoreCounts`). In both
directions the summand types and their labels are unchanged.

To transport a splitting, take an inducing class and use its witness of
occurrence. The witness can be projected (`StarBounded.rep`) or equipped
with the residual bound (`StarBounded.restoreRep`) without changing the
underlying class, so the same splitting maps work. The restriction of the
component pairing follows from the original correspondence on marked
occurrences (`StarBounded.restrictRealizes`, `StarBounded.restoreRealizes`).
Finally repackage each Weyl word with the same signs, permutation and
residual representative (`StarBounded.word`, and its inverse written out in
the proof). The parabolic data are carried across by the equivalence
`StarBounded.presentation`. The normalized map, extension and component
value then agree by construction, so the scalar equality applies to the
same intertwiner and vector in either direction (`StarBounded.scalar`).

The degree bound for `TableOcc` is the property attached to its
occurrence, since the occurrences of the restricted table are the subtype
carrying that bound.
