# The local map on a common family of traces

`TwistedEpsilonTracesStatement` combines the two spectral arguments
of Mœglin–Waldspurger, vol. 2, VIII.1.8(1)–(2), p. 952, and
VIII.3.6, pp. 965–968, with VIII.4.4(1), (6)–(7), pp. 975–978.
The field is nonarchimedean of characteristic zero.

Assume the measured comparison data, the two local induction
hypotheses and compatible expansions of
[TwistedMeasuredDefect](TwistedMeasuredDefect.md). These include
the proper comparisons, the point and transfer inputs and the
identifications at the two ends of the recursion. The ambient test
has its Haar line and the regular geometric input the dual Levi
line with discriminant normalization. Use the specified source
character and the neutral centralizer quotient measures.

There is a linear lift \(u\) of the constructed \(\epsilon\) on
classes vanishing near the exceptional parameters. Each \(u(f)\) is
bi-invariant under a compact open subgroup. The lift is chosen before
the spectral data. For the additional conclusions assume the following.

* The ordinary array represents the weighted character coefficients
  of `CharacterTower`. The bottom chart and the actual Levi chart
  use a common full height lattice with compatible trace values on
  all slices, as specified by `MeasuredPair.Aligned`.
* The weighted characters are smooth on the imaginary torus and
  coroot-rational in these coordinates, as in
  [TwistedThetaSpectrum](TwistedThetaSpectrum.md).
* For each of the chosen Levi traces, the bottom endoscopic class
  admits the elliptic or induced expansion of
  [TwistedTransferSpectrum](TwistedTransferSpectrum.md).

Then the reindexed class of \(\epsilon(f)\) has rapidly decreasing
coefficients and a coroot-rational spectral function on the complex
span of the traces. The same \(u(f)\) in the new coordinates is a
Schwartz representative for this span and evaluates on the common
regular locus to \(I^{\mathcal E}-I\). For the full tempered conclusion
one needs these traces to span the tempered functionals.

The sign convention is fixed by the two compact link identities.
Subtracting their proper terms as on p. 976 gives
\({}^c\theta-{}^c\theta^{\mathcal E}\) plus a compact correction
for the defect \(I^{\mathcal E}-I\). The line defining \(\varphi\)
after (5) on p. 977 prints the theta difference in the opposite order.
The spectral argument uses closure under subtraction in either order.
