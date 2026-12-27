# Ordinary images on the group and its Lie algebra

`Langlands.Endoscopy.Tempered.ImageDescentStatement` compares the support conditions for ordinary transfer in the character expansion used in AGIKMS, Appendix D.4, pp. 188–189. This is an auxiliary geometric comparison.

Fix a characteristic-zero field \(F\), a separable closure \(K\), and an ordinary context \(C\) for connected reductive groups \(G,S,H\) over \(F\). The groups are affine and locally of finite type. Let \(g\in G(F)\) and \(h\in H(F)\).

* If \(g\) is strongly regular, then \(h\) is an image of \(g\) in the sense of `TransferFactor.IsImage` exactly when there is a `PointDiagram C h g`. In particular the rational torus isomorphism on the inner form side and the lift of the conjugation can both be recovered.
* Suppose \(F\) carries the structure of a nonarchimedean local field. For \(h=\exp(y)\) and \(g=\exp(x)\) in the sense of `IsLieExponential`, there is an ordinary Lie diagram `C.Diagram y x` exactly when both \(g\) and \(h\) are strongly regular and \(h\) is an image of \(g\).

Strong regularity here uses geometric centralizers over \(K\). The comparison concerns image relations alone. It leaves the values of the transfer factors to a separate calculation.
