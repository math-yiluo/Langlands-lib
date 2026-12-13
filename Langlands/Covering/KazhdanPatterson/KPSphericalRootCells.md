# The two integral cells of the root average

At an integral permutation $w$ consider the normalized simple-root average
for adjacent indices $i,j$ and transposition $s$. Take the spectral parameter
compatible with the scalar character and a finite-index normal level contained
in the Cartan stabilizer.

* `rootAverage_pos` gives the permutation average at $s w$ for parameters of
  strictly positive order. The upper transvection reduces to the identity,
  so invariance under the congruence kernel removes it. Moving the remaining
  inverse reflection into the permutation gives the formula.
* Suppose $w^{-1}i < w^{-1}j$. For $x$ of nonpositive order,
  `rootAverage_nonpos` reduces the integral's pointwise integrand to the
  translated average at $T(x)$ from `KPSphericalRootTorus`. The upper factor
  on the left acts trivially. The lower transvection with parameter $x^{-1}$
  is integral, and conjugation by $w$ in the form $w^{-1}y(x^{-1})w$ keeps it
  lower triangular, hence in the Cartan stabilizer.
* For a unit, all factors defining $T(x)$ lie in the image of the integral
  splitting. Its projection identifies it with the split integral diagonal.
  The left diagonal symmetry gives the permutation average at $w$ in
  `rootAverage_unit`.
