# Laurent polynomial form of the standard integral

`UnramifiedPolynomialIntertwining` states a result for the full unramified character torus of a rational Borel and root model. For every Weyl element \(w\) there is a family \(D_w(\chi)\) of equivariant maps from \(I(\chi)\) to \(I(w\chi)\). `WeylIntertwiner` abbreviates this space of maps for a supplied pair of characters. Equality of homomorphisms specifies the translate. The file states the result without a proof.

## Denominators and numerators

For each inversion put \(z=\chi(a_\beta)\), \(Q=q_\beta\), \(b=q_{\beta/2}^{-1/2}\). The two polynomials `factorDen` and `factorNum` are

| direction | denominator | numerator |
| --- | --- | --- |
| reduced | \(1-z\) | \(1-Q^{-1}z\) |
| multipliable | \(1-z^2\) | \((1-Q^{-1}bz)(1+bz)\) |

`cDen` and `cNum` take the corresponding products over `R.inversions w`. They keep the numerator meaningful even at zeros of the denominator. The reduced formula cancels \(1+z\) before either polynomial is evaluated.

## Conditions on the family

`IsPolynomialIntertwiningFamily` requires the following properties.

1. For each open subgroup \(J\) and \(\kappa\in K\), on \(J\)-fixed vectors the value at \(\kappa\) has the form \(\sum_i a_i\chi(t_i)f(x_i)\), for a finite list of complex scalars, torus points and level points independent of the character and the vector. Inverse monomials use inverse torus points.
2. On each standard spherical vector the value at every point of \(K\) is `cNum`.
3. For each representative \(n\in K\) and each character in `R.InConvergenceCone` the integral of \(f(n^{-1}xg)\) over \(U\cap n\bar U n^{-1}\) is absolutely convergent at every \(g\). Multiplication by `cDen` gives \((D_w(\chi)f)(g)\). The measure gives the intersection with \(K\) volume one.

## Origin

Casselman, *The unramified principal series of p-adic groups I*, §3, Theorem 3.1 and Lemma 3.2, printed pp. 397–399, gives the spherical factors for regular characters and the geometric-series calculation in rank one. The polynomial statement is a derived version. In a simple step the part of a section vanishing at the closed cell contributes only finitely many shells for fixed level. Subtracting the spherical section times the value at the identity therefore leaves a Laurent polynomial contribution. The remaining geometric series has the denominator in the table. Multiplying the cleared simple steps along a reduced word gives the indicated product and finite rows. This formulation includes the extension of the cleared operator to singular parameters and does not assume the cocycle law.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
