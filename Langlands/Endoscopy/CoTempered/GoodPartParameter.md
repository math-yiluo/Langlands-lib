# Construction of the inducing parameter of the good part

`GoodPartParameterStatement` combines the two parameter computations in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120. The smaller inducing L-parameter and the GL parameter to be removed are constructed from their summands.

Take an original `StarKeyData` with inducing degree \(N\), a `GoodPart` presentation whose inducing key has standard degree \(N_g\), and `GoodPartCoordinates` over the same field. Assume both inducing packet presentations, the block character catalog, and block representatives compatible at the original key. Take segment parameters with the twist rule and a GL model of degree \(b\) for a multisegment \(d\). Each block of the bad half has a tensor presentation and corresponding segment string as in `BlockParameters.String`, and the multiset union of those strings is \(d\).

Write \(m\) for the remaining multisegment and \(\tau,\tau'\) for the smaller and larger tempered L-parameters. The two required standard presentations are

* \(\tau'\) from \(\tau\) and the paired central segments of \(d\),
* \(\phi_{\pi_0}\) from \(\tau'\) and the paired segments of \(m+d_+\).

Assume complete reducibility of L-parameters over this field and `SumGammaStatement`. Then \(N=b+b+N_g\), in particular \(N_g\le N\). There exist an L-parameter \(\phi_g\) of degree \(N_g\) with standard presentation \((m,\tau)\) and a common GL parameter \(\beta\) of degree \(b\) realizing the bad half and \(d\). Both original-minus-smaller differences of characters, for the associated Arthur parameters and for the inducing L-parameters, equal
\[
 \chi_\beta+\chi_{\beta^{c\vee}} .
\]
The two `StarFactors.ratio` functions agree on a punctured neighborhood of zero with all data except the inducing degree and the two inducing parameters unchanged. When \(N_g=0\) the original ratio is eventually one there.
