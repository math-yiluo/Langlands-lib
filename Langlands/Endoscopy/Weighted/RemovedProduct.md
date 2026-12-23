# Products of removed blocks in the induced families

This is the compatibility needed to apply the splitting at several
auxiliary places in Halleck-Dubé, Lemmas 16.14–16.15, pp. 154–155 and
17.17–17.18, pp. 179–180. It uses the ordinary splitting on every induced
face proved in `InducedConvolution`.

`SameData` requires two families to use the same induced datum at each
admitted row. This identifies the spaces in which the heights take values.
`removeProduct` keeps the first family's retained block and multiplies
the two removed blocks using the product measures and the sums of the
heights. The retained class coefficients are unrestricted.

`RemovedValues f` says that the value at any Levi of any row is the value
of the single table $f$ on its root subsystem. It implies compatibility
by evaluating the smaller row at its top Levi. Conversely,
`RemovedCompatible.values` constructs such a table from the removed
values of a compatible family. At the top this follows from the identity
cut, and at proper Levis it is exactly the compatibility condition.

By `InducedDatum.product_nodeAt`, the convolution of two such tables
gives the values of the product on every face. This proves
`RemovedCompatible.product`. If the retained blocks of the first factor
are compatible too, `Compatible.removeProduct` gives both compatibilities.
The auxiliary two-element partition in these proofs simply selects the
removed values. `values_removeProduct` identifies the table on any
partition, including its zero extension outside the admitted nodes.
Finally `removeProduct_ordinary` supplies the ordinary splitting for the
two removed tables and the table of their product, with a separate
partition for this splitting.
