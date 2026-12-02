# The degree-zero operator and finite projected levels at the source compact

This module has three theorems about one connected reductive group at a
special-vertex compact `K`, the Haar measure giving `K` mass one, the
quotient Haar measures of the Levi subgroups normalized by `K`, compact
pictures and density data with compact `K`, and a closed matrix height that
is integral on `K`. It follows Waldspurger (2003), VIII.2 and VIII.4.
Right invariance and inversion invariance of the source Haar measure
(`RationalDynamicSource.ambientHaar K hKc`) are instance arguments of the
operator construction and its finite-level consequence. The Fourier
covariance statement `RationalSemistandardFourierCovarianceStatement` uses
inversion invariance. `RationalSourceRankStepFromInputs` supplies these
instances through
`sourceAmbientHaar_isMulRightInvariant` and
`isInvInvariant_of_squareIntegrableWeight`.

`rationalSourceDegreeZeroOperator_of_synthesis` produces a linear operator on
the Schwartz space with `IsRationalDegreeZeroOperator` for the source Haar
measure. It uses orbit finiteness and source Fourier injectivity in
strictly smaller relative rank. For a Weyl section comparison `C` and
density data `Q` at `K`, it uses Schwartz membership of the synthesis,
the inverse identity of Theorem VII.2.5
(`SynthesisInverse.SynthesisInverseStatement`), the Fourier covariance of
Lemma VII.1.4, the induced character symmetries and the orbit comparisons of
Remark VIII.2.2, the component continuity of Proposition VI.3.1 and the
vanishing of the convolution of a cuspidal function with a proper wave
packet. The proof first derives the special compact properties and
`IsSourceCompactAt` from the special vertex, then the density sign, the
inverse input of the degree-zero construction, Weyl invariance of the
Fourier family, the geometric finiteness, the normal-level comparison and
the Fourier smoothness and analytic inputs. The proper Fourier kernel is the
cuspidal submodule by `sourceProperFourierKernel`, which uses the Fourier
injectivity in smaller rank. The operator `rationalSemistandardDegreeZero`
has cuspidal range by the kernel comparison and commutes with left and
right translations by the translation law. The two symmetry inputs give
commutation with complex conjugation, inversion and unitary unramified
twists. The left convolution law uses the convolution weights,
component continuity and convolution vanishing. The convolution weights
use integrality of the height on `K`.

`rationalCuspidalProjectedLevelsFiniteAt_of_degreeZeroOperator` proves that
an operator with the degree-zero laws for the source Haar measure gives
`RationalCuspidalProjectedLevelsFiniteAt`, as in Proposition VIII.4.1. It
applies `IsRationalDegreeZeroOperator.centralLevelSpan_eq_image_and_finiteDimensional`
with the split-center height statement, the square integrability of `Ξ`,
the special-vertex compact inputs from the joint special compact basis and
the conjugation integrability of VIII.3.2.

`rationalSourceProjectedLevelsFinite_of_synthesis` composes the two.

[Waldspurger (2003), VIII.2 and VIII.3–4, printed pp. 321–331](https://doi.org/10.1017/S1474748003000082)
