# Following a single flip to the inner plane

The comparison of signs in the mixed case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets* (arXiv:2410.13504v3, §7.6, proof of Lemma 7.6.1), uses the component of a Weyl element. This module gives a calculation with the Library's occurrence coordinates for the exceptional one-dimensional GL factor. It uses the determinant compatibilities of `MixedPairing.Comparison` and `MixedHead.Comparison` as hypotheses.

`det_flip` evaluates the component of `flipAll` for a one-block presentation of good type. The residual term is zero. The subtype of good GL positions has one element, so the sum consists of a single basis vector. Its determinant in additive notation is the block dimension modulo two.

In `InnerKeys.odd`, `StandardRange.sign` transports good type to the smaller rank. The catalog dimension formula gives equal dimensions for the original and swapped blocks. An inverse ambient comparison followed by deletion of the mixed block thus preserves the determinant one of the original flip.

`InnerKeys.coordinate` applies `InnerKeys.fiber` to the resulting vector. This produces a basis index and an equality of actual representatives. The two good blocks are equal to the swapped GL block. Provided the labels read that catalog block as the specified line and length, they give the required label at the selected index and two copies of it in the parameter of every occurrence. The length is one by `length_one`. This proves the coordinate assertions in `InnerKeys.Coordinate` without requiring a presentation of the plane or a distinguished ordering of its two blocks.
