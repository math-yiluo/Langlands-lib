# The highest twisted derivative of a segment quotient

Let $J$ be a segment quotient of rank $n$ with a twisting involution, and
let the test be an irreducible supercuspidal $\tau$ of positive rank $d$.
`SegmentModel.character` includes the twisted character in the direct sum
of finite twisted character spaces. `SegmentModel.divided_ne_zero_iff`
characterizes exactly which divided powers of `totalDerivative` are nonzero
on this vector.

* Order zero is nonzero.
* Order one is nonzero exactly if $2d\le n$, the last member of the segment
  is realized by $\tau$, and its base is realized by the conjugate dual of
  $\tau$.
* Every order at least two vanishes.

This is a single-segment consequence of the derivative convention of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.4.
For order zero, `character_ne_zero` uses nonvanishing of irreducible twisted
characters and injectivity of the rank inclusion. For order one,
`total_ne_zero_iff` handles ranks below $2d$ by the zero rule. Otherwise
write $n=d+m+d$ and apply `step_character` and `twisted_ne_zero_iff`.
For order two, below rank $4d$ use the divided power rank bound and cancel
its nonzero scalar. In larger ranks `total_twice` applies `twisted_twice`
to the two consecutive cuts. This uses the fact that shortening a segment
at both ends prevents a second match of the same ordered endpoints. Higher
powers factor through the square. These results require no choice of
Whittaker normalization and determine no sign relative to that normalization.
