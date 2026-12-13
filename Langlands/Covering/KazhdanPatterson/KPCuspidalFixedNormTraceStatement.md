# Fixed-norm trace comparison for anti-genuine tests

`KPCuspidalFixedNormTraceStatement` isolates a global trace formula input
for `KPCuspidalSpectralComparisonStatement`. This module proves how to
remove the restriction on the tests, conditional on the fixed-norm
comparison. It leaves the global input and existence of isotypic components
open.

## Statement

Use the hypotheses of `KPCuspidalSpectralComparisonStatement` through the
choice of the cuspidal realization \(S\). In particular the field contains
the required roots of unity, the cover satisfies `KPMezoAssumptionOne`,
the quotient measure is nonzero, finite and right invariant, and \(S\) is
trivial on the split centre, spherical at infinity and metic at every
finite place. There is to be a finite set \(V_0\) of finite places. For
any finite \(V\supseteq V_0\), use the same local linear components,
compatible local splitting data, prescribed character lifts
\(\widetilde\tau_v\), and Haar measures as in that statement. Take any
orthogonal family \(B\) of irreducible summands whose closed sum is the
discrete part. Let \(\iota\) consist of all those summands which are genuine
for \(\varepsilon\) and lift to \(S\) at every finite place outside \(V\).
Equivalent summands are counted separately.

For **every** family of irreducible admissible representations
\(\pi_{i,v}\) for which summand \(i\) is isotypic upon restriction to the
local cover at \(v\in V\), require `KPFixedNormHeckeComparison` for the
cuspidal class of \(S\), with coefficients
\[
 c_f(\mathrm{some}\ i)=\prod_{v\in V}\Theta_{\pi_{i,v}}(f_v),\qquad
 c_f(\mathrm{none})=-\prod_{v\in V}\Theta_{\widetilde\tau_v}(f_v).
\]
The tests are Schwartz–Bruhat functions on the twisted covers satisfying
\(f_v(a x)=\varepsilon_v(a)^{-1}f_v(x)\) for local roots of unity \(a\)
inserted into the kernel. Here \(\varepsilon_v\) is transported from
\(\varepsilon\) by the completion isomorphism on roots of unity.

As detailed in `KPHeckeMoment`, the comparison calls for one system of
irreducible unitary archimedean actions with integrated operators and one
real label per index. At each label separately and for each pair of tests,
the signed coefficients cut to that label and multiplied by the
archimedean traces must admit the vanishing Hecke moments. Extra terms
may be separated by distinct characters or by distinct isobaric data with
the stated Euler polynomial compatibility. The definition does not impose
a specific realization of the Hecke algebras or identify the labels with
particular norms.

## Why the test restriction suffices

`kpFinitePlace_genuine_of_isotypic` takes a nonzero intertwiner into the
summand. Irreducibility makes it injective. The equivalence from the
twisted presentation fixes coefficients, and
`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl` identifies their
images with the corresponding global roots of unity. Pulling back the
genuine action on the summand gives the local scalar action. The analogous
action on a prescribed lift is part of `IsKPCharacterLift`.

For a finite coefficient group \(A\) acting by \(\varepsilon\), the test
\[
 Pf(x)=|A|^{-1}\sum_{a\in A}\varepsilon(a)f(j(a)x)
\]
is anti-genuine. `distribution_antiGenuineProjection` proves that its trace
equals the trace of \(f\). By `BaseChange.distribution_leftTranslate_of_scalar`
the translate in the summand contributes the factor \(\varepsilon(a)^{-1}\),
which cancels the weight. `KPFixedNormHeckeComparison.of_restriction`
pulls comparison back whenever all coefficient vectors can be obtained on
the smaller test set. In `toComparison_of_antiGenuine` the local projections
provide this property simultaneously for all indices, including `none`.
`exists_integral_product_test` and `KPFixedNormHeckeComparison.toComparison`
then give the full `KPHeckeSpectralComparison`.

## Origin

The model is P. Mezo, *Comparisons of general linear groups and their
metaplectic coverings II*, equation (45) and §13, printed pp. 572–575
(`mezo-2001-comparisons-metaplectic-II`). The comparison there treats one
infinitesimal-character norm at a time, scaling the linear norm by the
cover degree. This formulation retains the separate comparisons and
allows the auxiliary Hecke data to depend on the norm and tests. The
restriction on finite tests is derived above from the scalar actions.
The statement has no premise of Mezo's Assumption 2. Establishing the
identity in this generality, including the matching of local lifts,
identification of the spherical fibre, treatment of proper Levi terms
and summability, requires further arguments beyond this model.
