# Complex Jacquet factors for rational diagonal lifts

The right translation by \(\operatorname{diag}(X,1)\) in Kazhdan and Patterson,
*Metaplectic forms*, §II.3, p. 134, contributes a Weyl-conjugate diagonal
weight and a change of additive variable. This module specializes
`kpRankTwoGaussComplexJacquetIntegral_eq_weights` to the arithmetic cover
and to the rational diagonal lifts used in the torus expansion.

`gaussComplexRationalUnit` embeds a rational unit into the completion at
\(p\) and sends it to the complex coordinate.

`gaussComplexCoverEquiv_upper` identifies the upper root in the split complex
cover. Its central coordinate is trivial because the additive group of the
completion is \(n\)-divisible and the coefficient group is killed by \(n\).
`gaussComplexCoverEquiv_snd_rationalDiagonal` uses the projection of the
adelic lift to identify its linear coordinate with the diagonal of the
embedded rational units.

`gaussComplexJacquetIntegral_eq_expansionFactors` uses these two identifications
and the prescribed split Weyl lift. The left diagonal contributes its local
Whittaker weight. The right diagonal contributes the weight of its Weyl
conjugate multiplied by \(p(X)^{p.\mathrm{mult}}\), which equals the
squared complex modulus of the embedded \(X\). The remaining integral has
the phase \(z\mapsto\psi(-e_p^{-1}(e_p(X)z))\), where \(e_p\) identifies the
complex completion with \(\mathbb C\). The Haar measure on the completion
is the transport of the chosen complex Haar measure by \(e_p^{-1}\).
