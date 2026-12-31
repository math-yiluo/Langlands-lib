# Negative projections at both auxiliary places

Consider `HasKPPairedTrace` with single index sets $B,W$, double index set
$D$, distributions $\chi_k,\psi_k$ and reference distributions $p=\chi_i,q$.
Assume `HasKPIntegralSpan` for the first family on $U$ and
`HasKPTraceSeparation` for each family. On any supported tests $y,t$ on
$U,L$ with $p(y),q(t)\ne 0$, `HasKPPairedTrace.double_negative` gives
one $k\in D$ satisfying both

$$
\operatorname{Re}\frac{\chi_k(y)}{p(y)}<0,\qquad
\operatorname{Re}\frac{\psi_k(t)}{q(t)}<0.
$$

This is a consequence of the mixed identities using the same indexed
families in both orders. The index may depend on the pair of tests.

## Selecting one character

`HasKPTraceSeparation` asks that on each subfamily $T$ in which every test
has finitely many nonzero entries, one can realize the indicator of equality
with a specified nonzero distribution. `hasKPTraceSeparation_of_models`
proves this for a family in which each nonzero entry is an irreducible
admissible character for the given Haar measure. Apply
`exists_kpCornerSelector` to the nonzero entries. The corner identity sees
the specified model and only finitely many entries of $T$. Select the model
among this finite list and scale its trace to one. The other entries of
$T$ invisible at the original level still have zero trace. Equivalence
implies equality of distributions, and equal distributions agree on the
chosen test.

## Switching the two places

For `HasKPMixedCancellation.negative_in_class` fix $y$ as above and select a
nonzero $\psi_j$ on $W\cup\{k\in D\mid\chi_k(y)\ne0\}$. The two local
finiteness assertions in the mixed identity justify this selection. Divide
the mixed sum by $p(y)$ and add the single sum. Taking real parts gives a
zero sum on this character class. Each single contributes one, and each
double contributes the first real projection. If $j$ is a single or a
double with positive projection, a double in the same class must have
negative projection.

By `rational_scalar`, the sum over $W$ divided by $q(t)$ is a nonzero
rational. Thus some $j\in W$ has nonzero second projection, by
`HasKPPairedScalar.real_single`. Apply the class argument to get a double
with negative first projection and unchanged second character. If the
second projection is positive, apply the class argument once more with
the places reversed. This preserves the first character and gives a
negative second projection as required.
