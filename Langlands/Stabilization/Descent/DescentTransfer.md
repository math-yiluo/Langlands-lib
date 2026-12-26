# Weighted transfer and vanishing in VII.7.8

`DescentTransferStatement` gives (5), the sum following it and the
vanishing lemma of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.8, pp. 894–899, conditional on the local and
arithmetic inputs below. It starts with the summands in (4).

A `DescentTerm` consists of a source orbital system $A$, matching rows
and a transfer $T$ to a common stable system $B$, a test $f$ and a weight
$h$ in complex units. Its value in the stable quotient is $h T[f]$. For
$Y_d$ and a common base term $Y_0$ use weights $\omega(h[y])$ and
$\omega(h_\star)$ respectively. Require that the base matching rows
determine stable classes. For each $d$, `Comparison` supplies

- the local data `DescentOutside` of VII.7.8(7) and the subsequent
  comparison of factors, indexed by the places $W$ outside $V$, with
  their products `h` and `star` equal to the two weights,
- the row identifications of `DescentRows` and the two character values
  $i=\omega_{\bar H}(i_{V,\mathrm{ad}})$ and $g=\omega(g_V)$, and
- `DescentRows.Laws` with the normalization scalar equal to the product
  `outside.change` of the local ratios. These hypotheses include the
  change of global normalization, covariance and the orbital identity
  at the end of p. 898.

Take the finite indexing bijection $e:D\simeq U$ of VII.7.5, the
three-factor quotient and the homomorphism $q_\infty$ of VII.7.6. A
triple $r_d$ must represent $q_\infty(e(d))$. Require compatibility of
$\omega_1,\omega_2,1$ on the pairwise groups as in VII.7.8(2). Require
also the two component evaluations on $r_d$, namely $i$ times the
outside character `outside.i` on the first component and $g$ times
`outside.g` on the second. These use the character identifications on
pp. 894–895 and 899. The statement takes these inputs, including all
local hypotheses, directly. It does not construct the geometric
realization or derive (4) from the double average.

There is a unique continuous character $\eta$ on $Q_\infty$ with the
indicated product formula and the following identities. Writing $z_d$
and $z_0$ for the weighted values of $Y_d$ and the base, one has
$$
 z_d=\eta(q_\infty(e(d)))^{-1} z_0,\qquad
 \sum_{d\in D}z_d=\left(\sum_{u\in U}\eta(q_\infty(u))^{-1}\right)z_0.
$$
The sum vanishes if $\eta\circ q_\infty$ is nontrivial. Indeed, quotient
descent gives $\eta$, the matching row comparison contributes the inverse
inside characters, and the product formula outside cancels the weight at
$y$ and supplies the base weight. The two remaining global inverse
characters are the inverse value of $\eta$ on the projected triple.
Reindex by $e$ and use finite character orthogonality.
