# Finite polynomial labels for cubic graphs of integral order actions

Fix a ring finite over \(\mathbb Z\), two elements \(b,b^*\) of the ring, the
relative dimension \(g\), and the square degree \(d^2\) of the polarization.
`cubicGraphBoundedLabels` consists of rational polynomials of degree at most
\(g\) whose values at \(k=1,\ldots,g+1\) are integers in the range from zero to
\[
  \operatorname{integralOrderIsogenyMultiplier}(1+b^* b)^{2g}
  (6k)^{2g}d^2.
\]
The bound comes from the square of the section rank of the corresponding
cubic graph bundle. Polynomials in this set inject into the finite product of
the ranges of their evaluations. Polynomial interpolation proves injectivity.

On an affine chart with the cubic bundle identified with the module used by
`ProjectiveEndomorphismGraphPieces`, consider a field-valued point with an
actual action and the Rosati equation for \(b,b^*\). The graph of the
endomorphism given by \(b\) has label the Euler polynomial of its cubic graph
bundle. The pullback comparison identifies the graph section rank used by the
piece test with the rank on the pulled-back polarized datum. In positive
powers this rank equals the evaluation of the Euler polynomial by ampleness.
Transporting sections through `Datum.cubicGraphPowerBundleIso` allows the
squared rank bound to be applied. Every natural number is at most its square,
so the evaluations satisfy the bounds defining `cubicGraphBoundedLabels`.
The geometric field test for the clopen pieces identifies the image with a
point in the piece for this polynomial. The geometric field may have any
characteristic.

This finiteness argument supplies the graph polynomial bound for the
relative endomorphism construction used in Kottwitz, *Points on Some Shimura
Varieties over Finite Fields* (1992), §5, p. 391.
