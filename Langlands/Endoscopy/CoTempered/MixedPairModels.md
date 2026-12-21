# Ordinary comparison on the ordered half twists

The two inductions in the mixed comparison of AGIKMS, Proposition 4.5.2
(arXiv:2410.13504v3, pp. 94–95), occur in opposite orders. This module
relates the segment models to the ordered block models of `MixedNormalized`.

* `Diagonal.pair_induced` identifies the centered two-term induction on a
  segment head $\gamma$ with
  $\gamma|\det|^{1/2}\times\gamma|\det|^{-1/2}$, transporting the rank from
  $r+r$ to $2r$. The proof compares the two-block shape with the uniform
  shape and computes the two centered exponents separately.
* `pairModelZeroEquiv` identifies the zero-parameter model with the binary
  normalized product by removing the zero twists. `pairModel_ofReal`
  identifies the complex-parameter model at real exponents with the binary
  induction of the real determinant twists by equality of the characters
  block by block. `halfPair_eq` specializes to $-1/2,1/2$.
* Assuming `TerminalProductStatement`, `presentedHalfPair` applies
  `PresentedDual.segment` to the head and socle at each shift and then
  `PresentedDual.product`. The resulting two-way identification has the
  standard pair in the source and `halfPair` of the socle in the target.
  The degree on each side is $2\ell-1$ for segment length $\ell$, which is
  `supportDegree` of the length-two Speh multisegment. The cuspidal
  presentations on both sides are retained.
