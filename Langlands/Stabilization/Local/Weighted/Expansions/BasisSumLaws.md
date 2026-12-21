# Partition, signed volumes and regrouping

`BasisSumLawsStatement` isolates the finite calculations used in Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.1–2, printed pp. 276, 278–279 and 281–282. The normalization is that
of `BasisSum`, with Euclidean volume, character signs evaluated on the
coefficient vectors, and $|\varpi|_F=q^{-1}$.

* `BasisPartitionStatement` identifies the classes with the nonempty
  fibers of the integral span map on unordered bases. Each base has
  cardinality $n$. Restriction to roots lying in $J$ preserves the fiber
  of $K\subseteq J$. A base generating every root integrally gives the
  greatest class, as used on p. 278. For arbitrary finite sets of
  characters the statement makes this last assertion conditional on
  such a base being given.
* `BasisWeightStatement` includes the empty and zero-vector conventions
  of pp. 281–282. It also states the effect of negating the coefficient
  vectors. Writing $b_\rho$ for `basisWeight χ ρ`, one has
  $b_{-\rho}(B)=(-1)^{\# B} b_\rho(B)$.
* `BasisRegroupingStatement` gives
  $\sum_J\sum_{B\in J} b(B)u_B=\sum_B b(B)u_B$ for any real weights.
  Every inner sum, also after multiplication by $(-1)^n$, has germ in
  $U_J$. Restricting to roots in $J$ preserves the sum for $K\subseteq J$
  with the same weights. The empty class in relative rank zero gives
  the constant one for $b_\rho$. In relative rank $n$, the inner sum
  with weights $b_{-\rho}$ equals `inverseClassSum` for $b_\rho$.
  Summing over the classes therefore gives $(-1)^n$ times the full
  sum for $b_\rho$.

The last two sign identities compare the scalar sums in II.3.2(3) and
(5) using the same logarithmic factors. The assertion stops before the
identification with any orbital integral or induced distribution.
