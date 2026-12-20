# Proof of the two paired extension formulas

`pairedExtension` proves `PairedExtensionStatement` under the inputs
listed in `PairedExtension`. The source is [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.10 p. 30,
Hypothesis 1.10.4 as used in §6.1 pp. 103–104, and Lemma 6.3.1 pp. 106–107.

The one-block balance reads \(N_G=N_{G_0}+2N_{G_1}\), with \(N_{G_1}>0\)
by `BlockImage`. Both groups have strictly smaller standard degree.
Specialize the lower-degree part of `PacketInput` to the residual key
and to the endoscopic parameter of the GL block. The argument then
applies `formulas_of_ecr`, which uses just ECR2 at the first and ECR1
at the second. The parameter hypotheses identify the chart and the
degrees. No temperedness of the GL block enters the trace calculation.

* For a residual element take \(U=1\) and a GL test of ordinary
  character value one. Apply the defining identity to a matching
  decomposition for the prescribed residual test. The GL factor drops
  out. `TensorRelation.apply` gives the residual distribution at \(s\),
  using ECR2 for a single term and the supplied sum relation in every
  other admitted length.
* For the reflection take \(U\) to be the GL chart extension and
  \(\epsilon=1\). At \(s=0\) the allowed residual tests are connected
  tests, since all points are in the identity component outside the
  even orthogonal case. Choose a principal match for the GL test.
  ECR1 identifies the first connected factor with the twisted character
  value one. The second factor is the residual distribution at zero.

In both cases `detect` uses `PairedScalars` and `PairedTrace` to turn
the identity into a weighted residual character equality on the allowed
tests. The determinant covariance of the scalars permits the extension
to all tests by `full_character` in `PairedComponents`. Interpolation
and cancellation on the marked fibre now give the residual component
sign or the value one, respectively. The resulting equalities on the
inducing spaces give the two pointwise section formulas by definition.

Finally the chart equation through the standard projection and its
surjectivity carry the Whittaker twist's involutivity to the quotient.
Every other projection intertwiner is a scalar multiple of this one,
so the same descent equation holds through all such maps. Equivariance
comes from the chart itself. These are the three parts of
`TwistedGL.IsArthurDescent`.
