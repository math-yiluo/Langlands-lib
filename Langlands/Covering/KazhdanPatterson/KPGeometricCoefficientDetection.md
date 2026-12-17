# Detecting coefficients from the full geometric sums

This module gives a conditional version of the coefficient argument in Mezo,
*Comparisons of general linear groups and their metaplectic coverings II*,
Lemma 11.1 and the proof of Theorem A(ii) on p. 571. Its distribution identity
is a hypothesis. The rank is greater than one and `KPMezoAssumptionOne` is in
force throughout the comparison.

A `DescendedLeviTerm` supplies two coefficient functions with descent data,
`SmallerComparison`, a choice of block, a linear class function and a covariant
covering orbital weight. It requires split orbital matching on primary classes
with nonzero linear coefficient and a compact ambient characteristic polynomial
bound on contributing linear classes after powering. For a proper Levi,
`compare_of_smaller` gives coefficient matching. The single-block case in that
lemma is impossible. Thus `toSplit` gives a `SplitLeviTerm` and `proper` proves
that the two contributions $L_j,T_j$ satisfy $L_j=nT_j$.

For the full group take a single block $B$, coefficients $a,b$ at $S$ and a
function $F$ on rational classes. `GeometricAgreement` asks for an identity

$$
 \sum_t a(t)F(t^n)+\sum_j w_j L_j
 = n\left(\sum_t b(t)F(t)+\sum_j w_j T_j\right)
$$

with finitely many such proper terms and common weights. `GeometricAgreement.full`
cancels the proper terms. `PowerOrbitalSupport` requires that each $t$ with
$F(t)\ne0$ is a power whose projected conjugacy class meets the projection of
the nonzero set of the test $f$. For a compactly supported test the images of
the relevant characteristic polynomials come from a compact set, so
`finite_ambientSupport` gives finite support of $F$.

For `eventually_compare_of_geometricAgreement` fix coefficient families $a_S,b_S$
and measures on the centralizer quotients of the lifts indexed by the central
power classes $P$ of `KPCentralPowerDetection`. They are nonzero and have orbit
pushforwards finite on compact sets. Assume that for each smooth anti-genuine
cover test $f$, for every sufficiently large finite $S$ with the outside unit
factorization, there are $F,z$ satisfying the support and geometric agreement
above and

$$
 F(i)=z(i) O_i(f),\qquad i\in P,
$$

where $O_i$ denotes the orbital integral for the chosen measure. The factors
$z(i)$ must be nonzero on the nonidentity unipotent classes and may vary with
$S$ and $f$. Then for all sufficiently large $S$, given coefficient descent
and `SmallerComparison` for $a_S,b_S$, one has
$a_S([x])=b_S([x^n])$ for every primary $x$.

Indeed, `exists_central_dual_tests` gives a fixed test for each nonidentity
unipotent index. On $P$ its orbital integrals equal the indicator of that
index. The class function $F$ therefore isolates the same index.
`CoefficientDescent.eq_at_unipotent` applies the discrepancy formula of
`KPRationalClassWeight` and cancels $n$ and the nonzero value of $F$ to obtain
the equality there. `eventually_compare_of_isolation` uses the finiteness of
the unipotent indices to make the bound on $S$ simultaneous, then applies
`compare_of_smaller`.
