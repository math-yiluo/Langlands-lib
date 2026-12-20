# Recovering graded characteristic polynomials

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–5, compares
traces on the transverse locus over every finite extension. This module
isolates a polynomial argument for extracting degreewise information from
such an alternating trace comparison when the degrees have separate weights.
It allows integer degrees and a common shift of the weights.

For families $P,Q$ of complex polynomials indexed by the integers,
`SeparatedRoots P Q` means that a complex number occurring as a root in
either family occurs in a unique degree across both. Multiplicities in
that degree are unrestricted. The lemma `separatedRoots_of_weights` uses
uniqueness of complex weight for $q>1$ when every root in degree $i$ has
weight $i+w$ for the same $w$ in both families.

Suppose the polynomials are monic with nonzero constant terms. For a finite
set $s$ of integers, `SeparatedRoots.eq_of_eventual` deduces $P_i=Q_i$ for
all $i\in s$ from equality for all sufficiently large $n$ of the two sums
$$
\sum_{i\in s}(-1)^i\sum_{z\in\operatorname{roots}(P_i)}z^n
\quad\text{and}\quad
\sum_{i\in s}(-1)^i\sum_{z\in\operatorname{roots}(Q_i)}z^n,
$$
where the inner sums use multiplicity.

The proof takes the product of the even $P_i$ and the odd $Q_i$ over $s$,
and the product with the roles reversed. Their unsigned root power sums
agree eventually by additivity and the signed equality. The uniqueness
theorem `eq_of_monic_of_eventual_rootPowerSum_eq` identifies the products.
At a root in degree $i$, the count in each product reduces to its factor
in degree $i$ by separation. At any other number both degree-$i$ counts
vanish. Thus the root multisets agree, which suffices by monicity over
$\mathbb C$. Purity of any particular geometric example is an input.
