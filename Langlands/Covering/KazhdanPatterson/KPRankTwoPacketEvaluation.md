# Evaluating a canonical row on a relative wave packet

Write a relative wave packet as

$$
  \Theta(g)=\int\sum_j c_j(x) E_j(i e(x),g)\,d\nu(x),
$$

where $e$ gives real coordinates on the relative parameter space and $\nu$
is `spectralMeasure`. For a continuous compactly supported adelic test
function $f$, `packetEvaluation` replaces each continued Eisenstein series
in this integral by its right convolution with $f$.

`canonicalRow_inner_packet` pairs the canonical row at the class of $g$
with any $L^2$ vector represented almost everywhere by the packet evaluated
at quotient representatives. It gives exactly `packetEvaluation` at $g$.
The hypotheses include a maximal Iwasawa compact subgroup, a closed matrix
embedding of positive size, square integrable inducing forms, smooth compactly
supported coefficients, and meromorphic continuations regular on the
imaginary axis in the sense used in `AdelicParabolicSpectrum`.

The proof uses `relativeWavePacketDescent` to obtain invariance under the
rational points and the split centre. This lets `canonicalL2Smoothing_eq_rightConvolution`
compute smoothing on any representative. Joint continuity on the relative
parameters follows by composing `continuous_eisensteinContinuation_imaginary`
with the linear inclusion in full coordinates. Compact support of $f$ and
the coefficients then permits the integral interchange in
`rightConvolution_packet_eq`.

`continuousRow_eq_iff` assumes that the continuous spectrum is this parabolic
packet space, as in `discrete_orthogonal_eq_borel` for GL₂. A vector there
is the projection of the row precisely when it has the stated pairings with
all such packets. In the reverse direction, the closed kernel of the inner
product with the difference contains every generating packet and therefore
the entire closed span. Orthogonal projection gives uniqueness.
