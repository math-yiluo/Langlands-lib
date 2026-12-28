# Colength and orders of a principal ideal

The discriminant on an affine chart gives a principal ideal. To compare
its colength with the orders used in local measures, one needs a formula
that allows a marked point even when its multiplicity vanishes.

For a Dedekind domain $A$, `PrincipalOrders.order` counts the occurrences
of an ideal in the normalized factorization of $(a)$. For $a\ne 0$ and a
nonzero prime $q$, `emultiplicity_eq` identifies this count with the
extended multiplicity. Ideal divisibility then gives `mem_pow_iff`,
namely $a\in q^n$ exactly when $n\leq\operatorname{ord}_q(a)$.
For a faithful extension to a Dedekind domain and a nonzero prime above
$q$ of ramification index one, `order_map` preserves this count by the
ramification formula for multiplicities.

Suppose $A$ is infinite and a $k$-algebra over a finite field.
For a list $L$ of distinct ideals with finite quotients containing every
maximal ideal at which $a\ne 0$ vanishes, `colength_eq_sum` gives

$$
\dim_k A/(a)=\sum_{q\in L}\dim_k(A/q)\operatorname{ord}_q(a).
$$

Indeed, group the factors of $(a)$ by their counts on $L$ and take
absolute norms. By `absNorm_eq` each norm on the right is a power of
$|k|$. The product is positive, so the principal quotient is finite as
well. Comparing exponents proves the formula.
