# Right averages of inducing sections

The group `standardCompactPreimage p` is the inverse image of the product of the standard compact groups at all places under an adelic projection `p`. It contains `infiniteCompactPreimage p`. These two subgroups relate the compact decomposition of adelic matrices to the finiteness hypothesis on the archimedean orbit of a section.

## Finite level and the compact orbit

Suppose `p` is a local homeomorphism and the full compact preimage is compact. For a function of finite level, `finite_standardCompactPreimage` shows that finite-dimensionality of the complex span of the archimedean compact translates implies the same property for the full compact preimage.

Fix a point \(b\) of the full compact preimage. For \(k\) close to \(b\), remove the infinite component of \(p(b^{-1}k)\) to get a finite component close to the identity. Openness of the projection gives a lift \(y\) of this component in the level neighborhood. Then \(z=b^{-1}ky^{-1}\) belongs to the archimedean compact preimage, and \(f(xk)=f(xbz)\). Thus these translates lie in the image under translation by \(b\) of the finite-dimensional archimedean orbit span. A finite subcover gives a finite sum of such spaces containing all translates.

## Averaging

For a continuous homomorphism \(i\) from a compact group, a finite Borel measure and a continuous complex weight \(w\), use `CompactHeightAverage.rightAverage` to integrate \(w(k)f(xi(k))\). The following arguments give `rightAverage_mem_kpEisensteinSections`.

* `HasFiniteLevel.uniform_conjugation` applies the tube lemma to conjugation by \(i(k)\). A single neighborhood of the identity suffices to send every element with trivial infinite projection into the level neighborhood under all these conjugations. This proves `HasFiniteLevel.rightAverage`.
* `IsArchimedeanSmooth.rightAverage` uses the compact integral criterion `archimedeanSmooth_integral` for a local homeomorphism. Covariance of enveloping derivatives expresses each derivative of a translate as a finite combination of translated derivatives with continuous coefficients, by `ArchimedeanGL.envelopingConjugationSmoothCoefficients`. Smoothness and finite level of the derivatives give the joint continuity required by that criterion.
* The left transformation laws for the power center, lifted unipotents and rational torus hold under the integral by associativity. Smoothness and finite level give continuity of the average.

These are consequences of the defining conditions on the inducing space. No invariance of the measure is needed for preservation of these conditions.
