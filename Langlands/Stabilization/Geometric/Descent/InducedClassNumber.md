# Finite class sets for the induced central torus

`InducedClassNumberStatement` isolates the arithmetic input for lifting
sections that are bounded away from $S$ in geometric descent. It is a
consequence of Platonov, Rapinchuk and Rapinchuk, *Algebraic Groups and
Number Theory*, vol. I, 2nd ed. (2023), §5.1, Theorem 5.8, p. 302,
proved in §5.2, pp. 308–309 (`platonov-rapinchuk-rapinchuk-2023-algebraic-groups-number-theory-1`).

Let $Z$ be an induced torus over a number field $F$. Consider families
$z=(z_v)_v$ in $Z(F_v)$ with $z_v=1$ at all but finitely many places.
There is a finite list $B$ of such families so that, given $z$, one can
choose $b\in B$ and $a\in Z(F)$ for which
$$
 a_v b_v z_v^{-1}
$$
belongs to a compact subgroup of $Z(F_v)$ at each finite place $v$.
The compact subgroup may depend on the place and the family. The assertion
imposes no condition on this product at the infinite places.

To see the relation to the cited theorem, embed these families
in the restricted product by their listed coordinates. In each adelic
double coset modulo integral levels and rational points that meets this
subset, choose one representative from the subset. The class number
theorem makes this list finite. Since the torus is commutative, two
representatives in a common coset differ by a rational factor times an
integral element at every finite place. The integral subgroups are compact.
This gives the stated, weaker form of finiteness. Enlarging $S$ to
include all the supports in $B$ then removes the factors $b_v$ outside $S$.
