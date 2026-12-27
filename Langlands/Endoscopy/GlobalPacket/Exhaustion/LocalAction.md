# Local Hilbert actions and traces on a common finite-dimensional image

`LocalAction` consists of a complex Hilbert space, a strongly continuous
norm-preserving group action by bounded linear operators and a unit vector.
The unit vector is available for restricted products. No invariance, irreducibility
or admissibility is part of this definition. `LocalAction.act` is the strong
integral of the action against an integrable scalar test, extended by zero for
other functions.

`LocalActionStatement` asserts the strong integration identity on integrable
tests for every measure on the second countable Borel group. For each finite-dimensional
subspace $U$ it also asserts the existence of a single bounded continuous function
$\phi$ such that
$$
  \operatorname{tr} R(f)=\int_G f(g)\phi(g)\,dm(g)
$$
for every integrable $f$ with $R(f)H\subseteq U$. The common subspace allows one
to use the same sum of diagonal matrix coefficients throughout the family.
The statement makes no assertion about the trace for other tests.

This is an internal Hilbert space lemma for using `SliceTraceStatement` in the
restricted Hecke comparisons of Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, and Mok, arXiv:1206.0882v5, §2.5, pp. 34–35.
The finite image condition has to be established for the local representations
in the comparison.
