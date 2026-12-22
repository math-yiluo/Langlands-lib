# Equations for a normalized commuting pair

Fix natural coordinates \(c\) of dimension \(d\) on the Lie algebra of
an affine group \(G/F\), a matrix representation \(\rho\), and a vector
\(x\) over the ground field. Write \(\chi_\tau(u)\) for the characteristic
polynomial of \(d\tau(u)\). For four vectors \(y,z,v,w\) over an
\(F\)-algebra \(A\), `pairEquations` lists the following values in \(A\).

* The product \(\prod_i (1-c_i(z))\).
* The coordinates of \([y,z]\).
* The coefficients of
  \(\chi_{\mathrm{Ad}}(y)-\chi_{\mathrm{Ad}}(x_A+v)\) and
  \(\chi_\rho(z)-\chi_\rho(w)\).

Over a field, vanishing of the product means that at least one coordinate
of \(z\) is one. This condition arises by dividing a nonzero vector by a
coordinate of largest absolute value. The remaining equations express
commutation and equality of two pairs of characteristic polynomials.
The perturbations \(v,w\) can be varied independently.

The goal of this construction is to apply a valuation estimate uniformly
over varying field extensions. `pairEquations_map` proves naturality for
algebra maps, using naturality of the coordinates, the Lie bracket and
the representation differential, and compatibility of characteristic
polynomials with ring maps. Evaluate the equations at four generic vectors
over the polynomial algebra on \(4d\) variables. The resulting family
`pairPolynomials` specializes to the original equations by
`pairPolynomials_eval`. Indexing the coefficients by all natural numbers
avoids any choice of degree cutoff.
