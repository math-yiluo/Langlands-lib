# The split and Jordan terms as one sum over ordered diagonals

Let $F,U$ be the two compact tests of a signed word pair. For an ordered
rational diagonal $t$, let $F_t,U_t$ denote the ordinary and covering
triangular kernels with root $t$. The latter uses the lifted power.
For coefficients $a,j\in\mathbb C$, `diagonalValue` applies one of two
functionals to a kernel $g$.

* For distinct entries of $t$ it integrates $g$ against the split weight
  at `splitAbelOrbit` for $t$, with coefficient $a$.
* For equal entries it takes `jordanPrimitiveMass` of $g$ at the chosen
  infinite place, with coefficient $j$.

Write $B(t,g)$ for the result. The definition `diagonalTerm` is
$nB(t,F_t)-B(t^n,U_t)$. In particular a regular root with coincident
powers uses the ordinary split weight and a covering Jordan primitive.

The theorem `diagonalTerm_hasSum` proves
$$
\sum_{t\in(K^\times)^2} \bigl(nB(t,F_t)-B(t^n,U_t)\bigr)
 = a\,\mathrm{abelWeightDifference}+n j\,\mathrm{jordanMass}.
$$
The two regular contributions are extended by zero from regular pairs,
using the finite support of the corresponding orbital tests as in
`KPJointSignedWeight`. For the scalar contributions the primitive mass
vanishes at the zero test, so the two Jordan summation formulas in
`KPJointJordanRoots` apply. The covering formula counts $n^2$ ordered
roots of a scalar power, accounting for both the outer $n$ and the
covering multiplicity inside `jordanMass`. The proof adds and subtracts
these four convergent sums and checks their summands in the three
possible regularity cases. The locally nonpower Mellin term and the
elliptic terms are separate from this formula.
