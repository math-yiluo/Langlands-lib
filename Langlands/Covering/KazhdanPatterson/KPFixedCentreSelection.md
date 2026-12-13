# Auxiliary tests and coverage of the spectral family

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §28, pp. 105–106,
use pseudo-coefficients at two places before separating the characters at
other places. For uniqueness as a subspace, a family selected in this way
has to retain enough summands to span the competing subspaces. This module
proves a sufficient condition for that step.

## Weights of auxiliary tests

Let $a(t)$ be the source weight of an auxiliary test and $b(t,i)$ the weight
of its $i$-th spectral summand. Let $J$ be a set of indices needed for
coverage. `SeparatesKPAuxiliaryTraces` requires the following properties.

* A chosen test $t_0$ has nonzero source weight. Its nonzero spectral weights
  all equal that source weight.
* For any $j$ in $J$ missed by $t_0$, there is a test with zero source weight
  whose spectral weights have nonnegative real parts, strictly positive at $j$.

`of_type_indicators` verifies these conditions for Kronecker symbols on a
set of labels. It uses the label of the missed summand for the second test.
This calculation does not assert the existence of local functions realizing
such weights.

## The trace argument

Suppose that for every auxiliary test and every tuple $f$ of test functions
at the free places one has a convergent identity

$$\sum_i b(t,i)\prod_v \operatorname{tr}\pi_{i,v}(f_v)=a(t)L(f).$$

`exists_kpPositiveProductTest` uses the compact open subgroup argument of
`Langlands.Representation.Character.ProductTraceMultiplicityOne`. At each
free place take a nonzero vector in the chosen irreducible representation
and a compact open subgroup fixing it. The unit of the corresponding Hecke
corner has trace equal to the dimension of the fixed vectors in each
admissible representation. The product of these dimensions is nonnegative
and is positive for the chosen index.

`survives` applies these functions to the test detecting a missed index.
Taking real parts would give a sum of nonnegative terms equal to zero with
one strictly positive term. Thus every index in $J$ survives. `normalize`
restricts the sum for $t_0$ to its nonzero weights and cancels the common
factor.

`HasKPFixedCentreProductTrace.of_auxiliary_tests` takes $L$ to be the
product of the target traces. Assuming the family in the prescribed central
character spans the competitors through $J$, the surviving family still
spans them. The required local properties of surviving terms and the weighted
identities are hypotheses. The test condition in particular needs control
of signs on the whole spectral family, including indices outside $J$.
