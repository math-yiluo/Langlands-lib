# Cancellation of compact roots in the Verma cohomology multiplicity

Given a finite set $C$ in an additive abelian group, `rootDifferences C f`
means the product of the commuting operators $1-T_a$ applied to an integer
valued function $f$, where $T_a f(x)=f(x-a)$. The definition expands this
product as an alternating sum over subsets. The identity
`rootDifferences_insert` gives the recursion for adjoining one element.

Suppose $P$ is finite, a real additive functional is strictly positive on $P$,
and $C\subseteq P$. Write $p_P$ for the multiset partition count and $D_C$ for
`rootDifferences C`. Then `alternatingPartitions_cancel` gives

$$
(-1)^{|C|}\,\mathrm{alternatingPartitions}(P,C\cup(-C),x)
 = (D_C p_{P\setminus C})\left(x+\sum_{a\in C} a\right).
$$

Indeed, the negative roots contribute the shifts $x-a$. Their subset sum
removes all parts in $C$ by `partition_cancellation`. For the positive roots,
the extra sign changes each difference $f(x)-f(x+a)$ into the difference
$f(x+a)-f(x)$. Induction on the positive roots accumulates their total shift.
Positivity ensures disjointness of the two sets of shifts.

For a compact Cartan take $P$ to be the positive system defined by a regular
$X_0$ and $C$ its compact positive roots. The functional is imaginary part at
$X_0$. Every compact root is positive or negative, and the sum of the compact
positive roots is $2\rho_C$. For a compact test module with weight basis of
weights $\beta_j$, assume that the relative cohomology for the maps to the
lowest Verma module is concentrated in degree $|C|$. The theorem
`multiplicity_eq_rootDifferences` substitutes the identity into
`signed_multiplicity_eq_partitions`. The compact intertwiner dimension in this
degree is therefore

$$
\sum_j (D_C p_{P\setminus C})
   \left(\beta_j+\rho_C-(\lambda+(\rho_P-\rho_C))\right).
$$

The concentration assumption is explicit. The calculation uses no character
formula for the test module.
