# The two orientations of a split classical wall

`SignPair` and `AngularPair` describe two ordered wall spectra by one
character of exponent zero, its inverse and a common degree. They also
require that the character recover the specified Weil values, via the
abelian coordinate in the real case.

Take a `PinnedPath` with simultaneous weight and folded paths `H` and
assume that the split centre of the source Levi \(L\) is the full
lattice. The path includes the standard Levi hypotheses and the
realization `H.weights`, in particular `H.P.P₁ = positiveWeights L`.
Let \(\alpha\) be a positive absolute coroot with restriction \(\beta\)
in `H.P.P₁`. Assume a fitting split twist and a bounded parameter.
The additive character parameter is a unit and the block measure
parameter is positive.

Let \(A_\alpha\) be the product of coordinate block determinants
`Parameter.rootValue`. Require that it be trivial on positive real
numbers in the complex Weil group, using `RealWeil.ofComplex` for a
real parameter. Write \(d,\delta\) for the degree and direction of
\(\beta\) in the indicated grading.

* Over the real field take `component` and grading scale \(1\).
  `real_sign_spectrum` supplies a real character \(\chi\) of exponent
  zero with \(\chi(\mathrm{abelianCoordinate}(w))=A_\alpha(w)\) for
  every real Weil element. The standard spectrum at \(\delta\) is
  `signSpectrum` for \(d,\chi\).
* Over the complex field take the trivial component and grading scale
  `complexDegree`. `complex_angular_spectrum` supplies a complex
  character \(\chi\) of exponent zero with \(\chi(w)=A_\alpha(w)\)
  for every complex Weil element. The standard spectrum at \(\delta\)
  is `angularSpectrum` for \(d,\chi\).

In both cases the spectrum at \(-\delta\) has the same degree and the
inverse character, again of exponent zero. The proof uses the singleton
model of `ArchimedeanBlockRanks`, the determinant evaluation and the
radial criterion. `PinnedPath.grading_singleton` reduces the direction
to this one model. Standardizing its additive character and measure
gives the stated list, and `RootSpectrum.blocks_neg` gives its dual.
These spectral identities leave the rank-one group homomorphism,
coordinates and representation action to be established separately.
