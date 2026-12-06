# The trace-density volume of a regular elliptic Harris centralizer

`harrisRegularEllipticCentralizerVolume` proves
`HarrisRegularEllipticCentralizerVolumeStatement`. The real slice centralizer
of each representative in a regular elliptic stable class has the same Haar
volume as the definite centralizer at the common positive trace-density scale
in `StableClassMeasures`.

The proof first matches the normalized real point with the prescribed
definite point at every real place. `multiplier_pos_of_isElliptic` gives a
positive multiplier, so `multiplier_normalized_eq_one` makes the normalized
multiplier one. Regularity gives a separable
characteristic polynomial, and equality of the characteristic polynomials
gives a conjugation over \(\mathbb C\). After this conjugation, the transported
Hermitian form and the definite form send the matched point to the same
adjoint, its inverse. The matrix of the transported form therefore commutes
with the matched point. The simple spectrum makes the matrix commutant
commutative, so the two adjoints agree on the whole commutant.

Conjugation identifies the compact unitary centralizer with the matrix image
of the real slice centralizer. For the reverse inclusion, the slice
condition makes the real multiplier square to one. In the definite matrix
model a diagonal entry of \(XX^*\) is a sum of squared norms, which excludes
the negative multiplier. The continuous bijection from the compact group
to the Hausdorff matrix image has a continuous inverse.

The same conjugation identifies the skew-adjoint Lie submodules and
preserves the real trace of matrix products. It transports the real Haar
measure with its trace density to the compact group at the same scale.
Nondegeneracy of the trace form on the definite skew-adjoint commutant
makes the normalized Haar measure unique. The homeomorphism preserves total
mass. Finally, stable conjugacy preserves regularity, ellipticity, the
multiplier, and all placewise characteristic polynomials. Since it preserves
the multiplier, the same scalar rescales the roots of those polynomials at
every representative. The prescribed definite point and its measure
therefore serve for every representative.

The statement isolates the comparison between the real centralizer volume
in the ordinary orbital formula and the compact-inner-form volume in the
stable formula of Kottwitz's Lemma 3.1. The proof uses the matrix charts
and exponential-box trace density of `HarrisKottwitzRealTests`.
[Kottwitz, *Inventiones Mathematicae* 108 (1992), p. 659](https://doi.org/10.1007/BF02100620).
