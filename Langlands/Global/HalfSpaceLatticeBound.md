# Reciprocal bounds for lattice vectors

Let $E$ be a finite-dimensional real inner product space, $L$ a countable
discrete additive subgroup with a fundamental domain $F$ for additive Haar
measure $\mu$, and $g$ a linear automorphism with absolute determinant one.
Choose $R$ such that
$$
  2^{\dim E}\mu(F)<\mu(B(0,R)).
$$
For each nonzero $x\in L$, prescribe a subspace $K(x)$ of half the dimension
of $E$. Then `exists_lattice_reciprocal_pair` gives $s\ge1$ and $x,y\in L$
with
$$
 x\ne0,\qquad gy\notin K(x),\qquad s\|gx\|=R,\qquad \|gy\|<sR.
$$
In particular the product of the two lengths is bounded by $R^2$. The
subspace may depend on the first vector. This is useful for selecting two
columns over a division algebra, where the span of a nonzero column in a
plane has half the ambient dimension over the ground field.

The estimate is derived from Mathlib's Minkowski convex body theorem
`exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`. Applying it
to the inverse image of the ball under $g$ gives a nonzero vector of
transformed length below $R$. The transformed punctured lattice is closed,
so choose $x$ minimizing that length and set $s=R/\|gx\|$.

`balancedStretch` multiplies $K(x)$ by $s$ and its orthogonal complement
by $s^{-1}$. The determinant is one by the dimension hypothesis. Apply
Minkowski again with this stretch composed with $g$. Any nonzero transformed
lattice point lying in $K(x)$ would have stretched length at least $R$.
The point obtained therefore avoids $K(x)$, and Pythagoras bounds its
length before stretching by $s$ times its stretched length.
