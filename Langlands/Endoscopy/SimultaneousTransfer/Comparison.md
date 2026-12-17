# A shared Levi coordinate from regular matching rows

This is the formal comparison step for Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.11 (1)–(4),
pp. 95–96, with the restrictions of I.3.4, pp. 62–63 and the transfer
rows of I.2.4, pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
It connects [regular row comparison](RowRestriction.md) with the
[filtered reduction](Filtration.md).

For a diagram $D$, a choice of layers $L$ and a family $m$ of ambient
matching rows, `Layers.RowComparison` requires the following data and
identities.

* For an elliptic index $e$, compare its rows with themselves using
  the identity on the source and any specified automorphism at the
  elliptic coordinate.
* At an extended index $i$ labelled by a proper Levi $p$, use a single
  matching family $n$ realizing the given Levi transfer. Compare every
  ambient restriction landing at $i$ with $n$, including postcomposition
  with **each** pair automorphism. The comparison uses the same source
  constant term $c_p$ in all cases.
* For each irrelevant restriction use `Matching.EmptyRestriction`, which
  requires vanishing of the corresponding ambient coefficient vectors
  on a separating family of evaluations.

The comparisons in the first two clauses mean `Matching.Restricts`,
which specifies pullbacks of evaluations and identities of finite
coefficient vectors. The hypotheses do not require equality of two
restricted images of the ambient transfer.

`ComparisonFromRowsStatement` assumes coverage of the extended indices
and these row conditions. Given an ambient transfer $T$, it asserts the
existence of a linear map $U$ on source classes satisfying all the
`Layers.Comparison` conditions. At a proper index $i$ the value is
$T_{p,i}(c_p x)$, with $T_{p,i}$ the given transfer. Every restriction
to $i$ of the corresponding component of $T x$ has this value, even
after a pair automorphism. The reason is that `RowRestrictionStatement`
compares each composite with this same Levi map. Using the identity
automorphism and then an arbitrary one gives invariance. Coverage gives
such a restriction at every proper index, and the embedding of elliptic
indices makes the top assignment unambiguous. The empty case yields
the required zero auxiliary coordinate.

This statement is conditional. The module neither proves the statement
nor verifies the orbital and coefficient identities in the geometric
setting.
