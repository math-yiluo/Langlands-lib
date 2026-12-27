# An inertia bound for the Jacobian

Let $F$ be a nonarchimedean local field, $K$ its separable closure, $O$ the
valuation ring of $K$ and $\nu$ the extension of the valuation of $F$ with
uniformizer order one. Let $k$ be a field with a specified algebra map to $O$.
For $n$ polynomials $f$ in $n$ variables over $k$, `InertiaFibre F f x y`
means that the $x_i\in O^n$ are distinct points with the same value under $f$,
that $\nu(y_i)>0$ for each multiplier $y_i\in K$, and that every inertia
element permutes the pairs $(x_i,y_i)$. The index type need only describe a
subset of the fibre.

For a finite index type, `InertiaFibre.jacobian_bound` proves
$$
  1\leq \nu(\det(df)_{x_i})+\nu(y_i)
$$
for each $i$. This internal bound is used in `PositiveToralFibre` for
order one of the inducing discriminant, as in Halleck-Dubé, Lemma 16.20,
(16.4.1), pp. 158–159.
It adapts the polynomial induction of `JacobianTrace` to inertia acting on a
finite set of points.

The sum of the multipliers is inertia fixed and has positive valuation.
If it is nonzero, `exists_int_addValuation_of_mem_inertiaFixedField` makes
its valuation an integer, hence at least one. The same bound holds for zero.
Induct on a polynomial $H$ over $O$ to bound the valuation of
$\sum_j H(x_j)y_j$ below by one. For constants this follows by factoring
out the integral coefficient. Addition uses the valuation inequality.
For multiplication by a variable, absorb the corresponding coordinate into
each multiplier. The new multipliers still have positive valuation and
transform by the same permutations. Finally `jacobianSeparator_exists`
gives a polynomial with value $\det(df)_{x_i}$ at $x_i$ and zero at every
other point in the list. Its weighted sum gives the asserted inequality.
