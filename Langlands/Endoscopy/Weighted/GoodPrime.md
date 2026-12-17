# A common prime condition at bounded rank

`WaldspurgerGood N p` encodes $(P_N)$ of Waldspurger,
*Endoscopie et changement de caractéristique*, §1.1, manuscript p. 6.
The weighted sequel *Intégrales orbitales pondérées*, §1.1, p. 1757,
imposes this condition at the rank of the datum. The prime $p$ must
satisfy $N+2\le p$. There are also three tests over the root systems
of rank at most $N$.

The indexing uses finite lists of roots and two free lattices in
coordinates of common rank $n\le N$. Here a list indexes each root
exactly once, as the root map of a root datum is injective. A root
system in its own span can be presented using the coroot lattice and
its dual, each with a chosen integral basis. Allowing extra central
directions up to rank $N$ leaves the tests on the roots unchanged.
The entry at $j$ in `corootValues R i` is
$\langle\alpha_i,\check\alpha_j\rangle$, regarded as rational.
The coroots span the dual on the root space, so these vectors record
all rational linear relations, even in the presence of a centre.

* For a linearly independent family $A$ of roots, test all rational
  combinations $\sum_{i\in A}c_i\alpha_i$ with integral values on
  every coroot. Require $p\nmid\operatorname{den}(c_i)$ for each $i$.
  Indeed these combinations constitute the saturation in the dual
  of the coroot lattice. Modulo $\mathbb Z[A]$ the order of each class
  is the least common multiple of the denominators, by independence.
  Thus the test expresses primeness to $p$ of the index, by Cauchy's
  theorem for the finite quotient.
* If the same kind of combination equals a root, require
  $1-\sum_i c_i$ to be zero or to have numerator and denominator
  prime to $p$ in lowest terms.
* For a reduced system and every base $b$, require $3(h-1)<p$ for
  $h=$ `Ngo.coxeterBound b`, one plus the maximum root height
  in the nonempty case. This gives the maximum component Coxeter
  number. For an empty system the bound uses natural subtraction
  from zero, giving the vacuous inequality $0<p$.

`WaldspurgerGood.mono` proves the condition at every smaller bound by
restriction of the quantifiers and transitivity of the rank inequality.
`WaldspurgerGoodEventualStatement` states the finite exclusion property
of §1.1 in these coordinates. It asks for a threshold depending only on
$N$, uniform over all the lattice presentations. This module leaves
that existence assertion unproved.
