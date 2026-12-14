# Fixed-norm trace comparison before separation

`KPWordTraceComparisonStatement` is an internal sufficient condition for `KPInvariantSpectralExpansionStatement`. It specifies what an ungrouped trace comparison would have to provide for the method of `KPSignedSatakeComparison`. Its truth is a separate mathematical assertion.

## Statement

The hypotheses, exceptional set, local topologies and measures, discrete decomposition, simultaneous cuspidal family $I$ and relation $L$ are as in `KPInvariantSpectralExpansionStatement`. In particular the arithmetic condition on $n,r'+1,c$ is `KPMezoAssumptionOne`. The assertion concerns every allowed test set $V$ containing the initial exceptional set, with $X$ the type of submodules of the covering $L^2$ space. A single choice of Haar measure at infinity, irreducible unitary representations on Hilbert spaces, integrated operators, and real norm labels indexed by $I\sqcup X$ serves all the tests.

For each real label $t$, each anti-genuine family of Schwartz–Bruhat functions on the covers at $V$, and each smooth compact kernel at infinity, the following data must exist.

* Coefficients $b$ indexed by $X$ and $a$ indexed by positive-rank cuspidal classes. On $L(i,x)$, $b(x)$ must be the finite product of the indicated local character distributions, gated by the norm label of $x$, times the operator trace at infinity. For every $i$, $a(\operatorname{cusp}(i))$ must equal the corresponding expression for the label of $i$ and the specified local lifts. Both prescriptions apply for every choice of representations satisfying the local conditions.
* An auxiliary index type $T$ with signed coefficients $q$ and parameter systems $u$ for all three types of terms. These must satisfy `KPSphericalCuspidalFamily.SupportedWordComparison`. Each standard Hecke scalar at each place outside $V$ has a bound uniform over the nonzero terms. For every word in these scalars and their conjugates, the sums weighted by the word converge unconditionally. The $b$ sum plus the $q$ sum equals the $a$ sum. For $b(x)\ne 0$, membership $L(i,x)$ is equivalent to equality of the parameter of $x$ and the prescribed system of $i$. Each designated cuspidal class of nonzero weight has its prescribed system. Nonzero linear cuspidal terms have the corresponding singleton isobaric parameters. Nonzero auxiliary terms have parameters given by products of a number of cuspidal blocks different from one.

The coefficients, auxiliary indices and parameters may depend on the test. The word identities for that test all use the same choices.

## Deduction of the simultaneous expansion

`kpInvariantSpectralExpansion_of_wordTraceComparison` keeps the exceptional set and all the infinite-place data and norm labels. For each test it uses `kpOutsideLiftFibre_compatible` and `SupportedWordComparison.extend` to complete the parameter assignment on zero terms. Then `WordTraceComparison.signed` and `SignedComparison.expansion` give the expansion. Every surviving covering term belongs to some prescribed fibre, hence is a genuine discrete summand in the given decomposition. Its weight is unchanged there. The coefficient of each linear singleton is the original $a$ at that class. Substituting these two identities transports the two trace prescriptions to the resulting `KPFiniteSatakeExpansion`.
