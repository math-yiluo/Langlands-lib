# Volume expansion of the correction family

`RootExpansionStatement` gives the finite root calculation behind
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.3.2, printed pp. 281–282, between formulas (4) and (5).
It is derived with the parameter normalization of II.1.5, p. 194,
and with an explicit convention for counting signs.

Use the inner product to represent a restricted root by a vector
$\alpha\in a$. Write $\rho(\alpha)=q_\alpha\alpha$ and let $T$ be the
set of all distinct nonzero restricted roots, including both signs.
Put $n=\dim a-\dim\mathfrak a_{\tilde G}$. For a positive chamber the
factor belonging to $\alpha$ is
$\exp(i\Lambda(\alpha) q_\alpha\log(b_\alpha)/2)$.
The assertion is that the regular limit of the weighted chamber sum equals

$$\sum_{B\subset T,\ |B|=n}
  \sqrt{\det(\langle\alpha,\beta\rangle)_{\alpha,\beta\in B}}
  \prod_{\alpha\in B} \frac{q_\alpha\log(b_\alpha)}2.$$

The Gram volume kills dependent sets. For an independent set, multiplying
it by the $q_\alpha$ gives the volume measured on the coefficient vectors
with the product of the signs of $\langle\alpha,\rho(\alpha)\rangle$.
This also gives zero if one coefficient vanishes. In relative rank zero
the empty determinant and product give one. Real logarithms are totalized
as in `correctionFamily`. The orbital application uses
$b_\alpha=|\alpha(t)-\alpha(t)^{-1}|_F$ in general position.

The printed sum on p. 282 displays no power of two. In this formulation
**every signed subset occurs**. If $q$ and $b$ are even in the root,
choosing just one root of each opposite pair gives the convention without
the factors $1/2$. Indeed an independent set of size $n$ has $2^n$ sign
choices of the same weight. Thus a sum with both signs and no halves
would count these contributions $2^n$ times. This counting convention
is separate from the overall rank sign used to invert the correction
matrix in (3).
