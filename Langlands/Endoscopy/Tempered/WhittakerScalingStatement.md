# The two rational pinnings associated to the Whittaker vector

`Langlands.Endoscopy.Tempered.WhittakerScalingStatement` relates the rescaled splitting in the proof of AGIKMS, Appendix D, Lemma D.3.1 (pp. 186–187) to the principal-triple convention of `KostantRootMaps`.

Take a rational splitting `P` over an algebraically closed extension in characteristic zero, with affine pinned torus. Let β be a bracket-invariant bilinear form on the Lie algebra after base change. Take a Galois-fixed vector \(Y\) in the sum of the negative simple root spaces satisfying \(\beta(X_a,Y)=1\) for the positive pinned vectors.

There is a Weyl-invariant and Galois-equivariant family of units \(b_i=\beta(H_i,H_i)/2\) on all roots. Here \(H_i\) is the tangent of the coroot. Equivalently \(b_i=\beta(e,f)\) whenever \(e,f\) are vectors of the corresponding opposite weights with bracket \(H_i\).

The positive vectors \(b_a X_a\) define a rational pinning `t`. There are positive integral coefficients \(c_a\) expanding the principal cocharacter in the simple coroots and a second rational pinning `r` with vectors \(c_a b_a X_a\). Its principal lowering vector is \(Y\). The associated `KostantRootMaps` exist, and for any such maps the positive tangents are exactly the vectors of `t` while the negative tangents sum to \(Y\).
