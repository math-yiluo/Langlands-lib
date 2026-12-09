# Kottwitz's real test functions on the regular semisimple locus

The three propositions are in `Langlands.Shimura.KottwitzReal`. When the
finite test restricts the geometric side to regular semisimple classes, the
real test is evaluated there through the stable orbital values in Kottwitz's
Lemma 3.1. The trace on the spectral side still uses the packet-average
formula of Lemma 3.2.

## Real test functions

`HarrisKottwitzRegularRealTestsStatement` specializes
[`HarrisKottwitzRealTestsStatement`](HarrisKottwitzRealTests.md) in three
places. For every Haar measure on the norm-one group, it asks for
`StableClassMeasures` at regular semisimple points. It asks for
`HasRegularStableOrbitalValues` both for each signed pseudo-coefficient and
for their pointwise average. Regular semisimplicity is the condition that
the matrix at each real place has distinct complex eigenvalues.

`HasRegularStableOrbitalValues` specifies the signed stable orbital integral
for every compatible measure package on a regular stable class. The integral
vanishes at non-elliptic points. At an elliptic point it is the trace of the
coefficient at that point times the compact-form sign, divided by the Haar
volume of the compact inner form of the centralizer modulo the positive
split centre. The predicate records the value equalities.
`integrable_orbitalTest_of_isSemisimple` gives individual orbital
integrability for the test functions, and finite linear combinations give
integrability for the packet average.

For an irreducible coefficient the proposition gives a central character
\(\chi\) and a finite positive component count for the real group modulo
its full centre. For every Haar measure on the norm-one group it gives a
nonempty discrete-series packet at the dual infinitesimal character and
inverse central character, enumerated up to equivalence without repetitions.
The signed pseudo-coefficient traces, finiteness of relative cohomology
in every degree, and average trace at each irreducible admissible \(P\)
of central character \(\chi^{-1}\) follow the all-semisimple formulation.
For packet size \(m\), that trace is
\(\operatorname{EP}(P)/(m\,|\pi_0(G(\mathbb R)/Z(\mathbb R))|)\).

## Reduction to the real inputs

`HarrisKottwitzRegularRealInputsReductionStatement` states the implication
from three propositions.

- `HarrisPseudoCoefficientExistenceStatement` gives a centrally covariant
  signed pseudo-coefficient for each member.
- `HarrisRegularPseudoCoefficientStableOrbitalStatement` gives the
  regular part of Lemma 3.1 for each of those functions. The packet average
  has the common regular stable orbital value by linearity.
- `HarrisEulerPoincareTraceStatement` is the summed form of Lemma 3.2.
  Dividing its trace sum by the packet size gives the required average trace.

The discrete-series packet comes from `harrisDiscreteSeriesPacket`. The
assembly is the regular-locus form of
[`harrisKottwitzRealInputsReduction`](HarrisKottwitzRealInputsReduction.md),
with the averaging and Haar-measure scaling of orbital values read on the
regular locus. `HarrisStableOrbitalEllipticLimitStatement` extends the
elliptic value to singular semisimple points, and
`HarrisStableOrbitalNonEllipticVanishingStatement` extends the non-elliptic
vanishing to those points. Both extensions are unnecessary here because
the regular Lemma 3.1 premise already covers the two cases on the required
locus.

## Central projection

`RegularCentreProjectionStatement` is the regular form of
[`exists_centrallyCovariant_with_stableOrbitalValues_and_traces`](RightFrame/HarrisTaylorCMKottwitzCentreProjection.md).
In universe zero, fix a Haar measure on the norm-one group, the central
character \(\chi\) of the finite-dimensional coefficient and a natural
number \(N\). Starting with a test function with split-centre covariance,
regular stable orbital values and trace \(\operatorname{EP}(P)/N\) for each
irreducible admissible \(P\) of central character \(\chi^{-1}\), the
proposition gives a test function covariant under the full real centre by
\(\chi\) and satisfying the same two identities. The quotient is in
\(\mathbb C\).

The mathematical construction is the weighted average with Haar
probability measure over the compact centre of the norm-one group, as in
the Library's all-semisimple projection. Central translation multiplies
each real-place matrix by a nonzero scalar, so it preserves regular
semisimplicity. It preserves ellipticity, the compact-form sign and
volume, and multiplies the coefficient trace by \(\chi(z)\). This factor
cancels the weight \(\chi(z)^{-1}\). The inverse central character of
\(P\) gives the preservation of the integrated operator. For a zero
coefficient space the zero test has both required values, as in the
all-semisimple projection.

## Source

R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, registered as
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
Section 1 on printed p. 657 gives the discrete-series packet and the
signed pseudo-coefficient convention. Section 3 on printed pp. 658–659
gives split-centre covariance, the regular case of Lemma 3.1, the
packet average, and Lemma 3.2. The appeal to Shelstad for the general
semisimple case is on printed p. 659. Equation (4.1) and Lemma 4.1 on
printed p. 660 give the trace formula and the stable-class regrouping
underlying the application of central projection. [Original article](https://doi.org/10.1007/BF02100620)
