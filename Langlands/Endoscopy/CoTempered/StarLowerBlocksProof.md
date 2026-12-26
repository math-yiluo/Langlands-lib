# Recovering the labels and realizing the shortened multiset

`starLowerBlocks` proves `StarLowerBlocksStatement` for the parameter change
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Theorem C.4.3.

At a tempered key, each good block has Arthur dimension one. Compare the
two descriptions of its trace supplied by the tensor catalog and the
labels. On a positive diagonal torus, the character of the length $n$
factor lies between $s^{n-1}$ and $n s^{n-1}$ for $s\geq 1$. This is the
estimate of `Initial.Characters`. Its `InitialOrdinary.lengthLe` recovers
the length before the Weil classes have
been identified. Evaluation at the identity of the Deligne group and
cancellation then recover the Weil trace. The common coordinates identify
these traces for any two occurrences of the same Weil index, even at
different keys. Apply `InitialOrdinary.matchLabel` with auxiliary lengths
one to see that their Weil labels coincide. Choose the resulting name for
each occurring index, using the given $ρ$ for unused indices.

Induct on the multiset of blocks. Keep an unmatched block unchanged, delete
a match at length two, and use the inverse shape equivalence to insert
a shorter block at every match of greater length. `StarBlockChangeStatement`
gives the good type of insertions and the ordinary determinant comparison
at each step. Degree changes are even. The recursion for `lowerBlocks`
tracks multiplicities, including coincidences with existing shorter blocks.

The ordinary determinant compatibility and surjectivity transfer equality
of determinant products on the Weil group to equality of catalog characters.
`StarCatalogKeyStatement` now realizes this multiset in the original family.
The common labels identify the two multisets at the original and the
resulting key because both bad parts vanish.
