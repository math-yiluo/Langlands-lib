# The character at a single GL block

In the single-pair case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.10, the GL part of the inducing representation in `SliceChart` is an external tensor product over one index. To compare such characters on the two sides of the ordered transfer of §1.6, this module passes to the block group and its fixed Haar measure.

`SliceChart.Single` specifies length one and identifies the block at index zero. `Single.coord` evaluates there, using the product homeomorphism and group isomorphism over a singleton. `Single.equiv` identifies the external tensor representation with the pullback of the block representation. On pure tensors the singleton tensor equivalence evaluates at the same index, so the two actions intertwine.

`Single.Normalized` requires evaluation to take the GL measure in the parabolic chart to the Haar measure on the block group. Under this hypothesis `Single.theta` computes the chart's inducing character on any GL test by transporting the test through the inverse coordinate map and applying the block character. The proof uses character invariance under the representation equivalence, then character pullback along the measure-preserving group isomorphism. The normalization has to be checked for the particular chart.
