# Reduction of the normalized intertwining cocycle relation

The theorem `normalizedCocycleReduction` proves `NormalizedCocycleReductionStatement`.
It derives the relation of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (1),
from four propositions. They supply unnormalized rational presentations, the pair factors
of the normalization, the composition of length-additive convergent integrals, and the
inverse relation for an adjacent transposition. The latter two inputs correspond to
Waldspurger, *La formule de Plancherel pour les groupes \(p\)-adiques*, IV.1 (12),
and the rank-one normalization in Shahidi, *Local coefficients and normalization of
intertwining operators for GL(n)*, Theorem 3.1.

## Composition when lengths add

For \(\ell(\tau\sigma)=\ell(\tau)+\ell(\sigma)\), take any three normalized
presentations with their underlying unnormalized presentations. If \(c\) is at least the
three convergence bounds, the region
\[
\operatorname{Re}(s_i-s_j)>c\qquad (i<j)
\]
is open and nonempty. The inversions of \(\tau\) pull back along \(\sigma\) to ordered
inversions of \(\tau\sigma\). Thus the region satisfies the convergence inequalities for
all three integrals, including the \(\tau\)-integral at \(\sigma s\).

The normalized denominators and the two normalizing numerators for \(\sigma\) and
\(\tau\) are nonzero on a common dense open set. Its intersection with the convergence
region is open and nonempty. There the unnormalized values compose by
`IntegralCocycleStatement`. The scalar multipliers \(b/a\) compose by the product
identities in `CocycleRegular`, which also give nonvanishing of the product normalizing
numerator. `comp_eq_of_eqOn_open` extends the resulting cleared relation to every
parameter.

## Reduction to adjacent transpositions

Unnormalized presentations and pair factors give normalized presentations by
`exists_isNormalizedPresentation_of_pairFactors`. The two associativity lemmas choose three auxiliary
presentations in a chain of three permutations and apply `chain_comp_of_right` or
`chain_comp_of_left`. Consequently, given the identities for the first two successive
steps and for the last two successive steps, either association of the full composition
implies the other.

For an adjacent transposition \(t\), consider the relation for \(\rho t\). If its length
is additive, the integral argument applies. Otherwise write \(\rho'=\rho t\), so
\(\rho=\rho't\) and the latter product has additive length. Apply associativity to the
steps \(t,t,\rho'\). The first two steps use `NormalizedAdjacentInverseStatement`.
The other compositions use length additivity for \(\rho't\) and for \(\rho'(t^2)\).
This proves the relation whenever the first step is adjacent.

Finally, induct on \(\ell(\sigma)\). The identity permutation gives a length-additive
product. Every other permutation has a right descent \(t\), so \(\sigma=\sigma_1t\)
with \(\ell(\sigma_1)=\ell(\sigma)-1\). In the chain \(t,\sigma_1,\tau\), use length
additivity for \(\sigma_1t\), induction for \(\tau\sigma_1\) on the permuted blocks, and
the adjacent case for \((\tau\sigma_1)t\). Reassociation gives the relation for
\(\tau\sigma\). All identities are in the cleared form demanded by
`NormalizedCocycleStatement`.
