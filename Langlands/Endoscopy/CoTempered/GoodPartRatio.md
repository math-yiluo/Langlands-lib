# The quotient of gamma factors for the good part

`GoodPartRatioStatement` is the character and gamma-factor comparison in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120. It uses `StarKeyData` for the original presentation \(p\), `GoodPart` for the transition to \(q\), and `GoodPartCoordinates` for the new inducing parameter \(\psi_g\). Write \(\phi_g\) for the new inducing L-parameter. Both inducing keys must have the packet table's presentations. Assume `BlockTraceCatalog` and an Arthur block realization \(R\) respecting conjugate duals, compatible at the original inducing key.

Let \(d,m\) be GL multisegments. Assume `SegmentParameters` and the following presentations of L-representations.

* The associated pieces of the bad half of the original inducing parameter and the pieces of \(d\) each realize the same \(\beta\).
* The tempered parameter \(\tau'\) is given by \(\tau\) and the paired central pieces of \(d\).
* The smaller parameter \(\phi_g\) is given by \(\tau\) and the paired pieces of \(m\). The original \(\phi_{\pi_0}\) is given by \(\tau'\) and the paired pieces of \(m+d_+\), with the positive multisegment \(d_+\) formed as in `StandardModules.positive`.

Assume also `SumGammaStatement` and complete reducibility of the matrix actions of all L-representations over the common local field. Then on the whole Langlands group,
\[
 \chi_{\phi_{\psi_0}}-\chi_{\phi_{\psi_g}}
 = \chi_\beta+\chi_{\beta^{c\vee}}
 = \chi_{\phi_{\pi_0}}-\chi_{\phi_g}.
\]
Here the subscript \(\phi_\psi\) denotes restriction to the norm diagonal. The original `StarFactors.ratio` and the ratio with the new inducing degree, \(\psi_g\) and \(\phi_g\) agree on a punctured neighborhood of zero. If the new standard degree is zero, the original quotient is eventually one on that neighborhood. The same GL representation, quadratic lift, additive character and measure occur in both ratios. No parity condition on the GL factor is added.
