# Original block labels for successive adjacent exchanges

`BlockOrder w l` records a reduced decomposition of the permutation $w$ of
$m$ blocks by listing the pairs of original blocks exchanged. Its constructors
are the empty decomposition of the identity and a step for $w s$ with $s$
an adjacent exchange of positions $i,j$ and $\ell(ws)=\ell(w)+\ell(s)$.
Here $s$ acts first. The new list starts with $(i,j)$ and replaces each pair
$(a,b)$ of the remaining list by $(s^{-1}a,s^{-1}b)$. Thus the labels are
suitable for looking up the two initial representations and their parameters
in each maximal coefficient.

`exists_order` uses strong induction on the inversion count. A nonidentity
permutation has a descent in adjacent positions. Composing on the right by
their transposition lowers the count by one. Obtain an order for the shorter
permutation and prepend the transposition, using its square equal to one.
This also covers empty and singleton index sets through the identity case.

`enumeration` proves that the list has no repetitions and that its finite
set is exactly the inversions. For each step,
`permutationInversions_mul_of_length_additive` gives the disjoint union of
the singleton inversion of $s$ and the remaining inversions pulled back by
$s^{-1}$. Injectivity of this relabelling preserves the absence of repetitions.
Consequently `length` gives the inversion count and `prod` turns an ordered
product of commuting factors into the finite inversion product. `step_iff`
uses the same union to split any condition on the inversions, in particular
a condition on the inducing exponents.

This is the type A combinatorics of the reduction to maximal steps in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.3,
pp. 41–42. The explicit ordered list connects that reduction to the block
inversion factors in the Library.
