# Power roots in the characteristic polynomial algebra

For an invertible matrix $g$ over a field $F$, `kpCharpolyPower n g` means
that the image of $X$ in $R=F[X]/(\chi_g)$ is an $n$-th power. This condition
makes sense even when $\chi_g$ has multiple roots. It is an internal device
for descending local powers in the geometric comparison for the KP cover.

For positive $n$ and $F$ of characteristic zero, `kpCharpolyPower_iff`
reduces this condition to testing the image of $X$ in every residue field
of $R$. In one direction a quotient map takes powers to powers. The proof
of the converse uses two facts.

* `isUnit_charpolyRoot` follows from the nonzero constant term of $\chi_g$,
  which is the determinant of $g$ up to sign. The difference between this
  constant and $\chi_g$ is divisible by $X$, so the class of $X$ divides a unit.
* `exists_pow_of_maximal` works in any commutative Artinian ring in which
  $n$ is a unit. For a unit $a$, combine the given roots of its images in
  the residue fields using the decomposition of the quotient by the
  nilradical. A lift $x$ satisfies $x^n-a$ nilpotent, so $x^n$ and $x$
  are units. The derivative $n x^{n-1}$ is a unit. Mathlib's Newton lifting
  theorem `Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero` then
  gives a root of $X^n-a$ in the ring.

Finally `kpCharpolyPower.exists_root` evaluates a root at $g$ by
Cayley–Hamilton. Its value $x$ is invertible since $x^n=g$. It belongs to
$F[g]$, so every invertible matrix commuting with $g$ also commutes with
$x$. This last implication needs no characteristic restriction.
