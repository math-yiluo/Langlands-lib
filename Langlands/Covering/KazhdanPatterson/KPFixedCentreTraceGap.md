# Finite support for products of local traces

Let $I$ index a family of trace products. `HasKPTraceGap t` means that $|t_i|$ has a uniform positive lower bound where $t_i$ is nonzero. Two sources of this bound are formalized here.

* Natural number values give the bound one.
* If the central average of a test is an inverse coefficient of an admissible irreducible representation, `HasKPTraceGap.of_inverseCoefficient` gives the bound for traces in a family of admissible irreducible representations with that central character. Indeed a nonzero trace forces equivalence by `IsKPInverseCoefficient.equiv_of_trace`, and hence equals the trace in the original representation. If that trace is zero, every trace vanishes.

For a family $\Phi(f,i)$ of traces and a condition $A(i)$, `HasKPTraceMajorant` asks for one test with a gap whose trace is nonzero on $A$. `HasKPWeightedFiniteness` asks that for any weights $t$ with a gap, summability of $t_i\Phi(f,i)$ for every test $f$ imply finiteness of the set where $t_i\ne 0$ and $A(i)$ holds.

## The product argument

At finitely many places $v$ let $\Phi_v$ be such trace families, with test spaces allowed to depend on $v$. Assume the products of the traces, multiplied by a common nonzero scalar, are summable over $I$ for every test tuple. At one place $b$ with nonempty test space assume weighted finiteness for $A_b$. At all other places assume trace majorants for $A_v$.

`HasKPWeightedFiniteness.product` proves that only finitely many indices satisfy all $A_v$. Choose the majorants and use the product of their traces as the weight at $b$. A finite product of functions with gaps has a gap by multiplying the lower bounds. Vary the component at $b$ in the summability assumption and divide out the common scalar. Weighted finiteness now bounds the required set.

## Application to comparison pairs

`HasKPPowerComparisonTests.majorant` uses the normalized subgroup indicator in a comparison pair to cover any **fixed finite list** of tests at an unrestricted place. The condition is detection by at least one test in that list. `HasKPPowerComparisonTests.weightedFiniteness` uses the periodic coset criterion for the condition of nonzero trace on a specified periodic elliptic test, assuming common central action. The product argument can use these together with a test having an inverse coefficient as its central average at the supercuspidal place. Finiteness here concerns the imposed detection conditions, with no uniformity as the lists or periodic cosets vary.
