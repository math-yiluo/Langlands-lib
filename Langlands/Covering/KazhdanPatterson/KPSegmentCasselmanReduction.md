# Central and spectral tests for a covered segment cosocle

A segment head has the prescribed ambient central character
(`IsKPSegmentHead.hasCentralCharacter`, from the module
`CoverParabolicCentralCharacter`). A real determinant twist can therefore
use that character to unitarize the head
(`IsKPSegmentHead.exists_kpRealPower_unitaryCentralCharacter`).

The determinant character is trivial on the lifted unipotent radical.
`kpNormalizedJacquet_realPowerTwistEquiv` identifies the normalized
Jacquet module of a real determinant twist with the twist, restricted to
the covered Levi, of the normalized Jacquet module. It sends the class of
a vector before twisting to the same class after twisting. Thus the strict
spectral tests can be computed using the Jacquet modules of the given
cosocle and the determinant values of their central elements.

`HasStrictUnitaryKPJacquetSpectra` is the following predicate on a genuine
smooth representation. For every real exponent \(s\) such that the
determinant twist by \(s\) has a unitary central character, that twisted
representation satisfies the strict maximal-cut test
`HasStrictKPMaximalJacquetSpectra`. The quantification is guarded by
unitarity, so the predicate says nothing about twists whose central action
is not unitary.

The strict spectral test in `KPCasselmanSufficiencyStatement` has witnesses
even when a Jacquet module has generalized eigenspaces. The zero module
uses the polynomial \(1\), and a scalar action by \(a\) with \(|a|<1\) uses
\(X-a\). For an extension, apply the annihilator of the image vector
first. Its value lies in the kernel and lifts to the first representation
of the exact sequence. Applying an annihilator there gives a product
annihilator on the middle representation. Intertwiners commute with
polynomials in a group action, and every root of the product is a root of
one of the factors. The test is also invariant under isomorphism.

`IsKPSegmentHead.essentiallySquareIntegrableModuloCenter_of_maximalJacquet`
takes `KPCasselmanSufficiencyStatement` and
`HasStrictUnitaryKPJacquetSpectra` for the head as hypotheses. It
unitarizes the central character by a real determinant twist and applies
the sufficiency statement to the twisted head. This yields the smooth-dual
coefficient condition for the prescribed Haar measure, which is essential
square-integrability modulo the actual centre.

These are the central normalization and spectral steps used in applying
the sufficient direction of Ban and Jantzen, Theorem 3.4 (printed p. 326),
to the Jacquet modules in Kaplan, Lapid and Zou, Proposition 7.2 (printed
p. 1082).
