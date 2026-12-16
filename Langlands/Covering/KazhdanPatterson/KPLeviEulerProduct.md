# The Euler polynomial of a covered Levi product

Let $M$ be an ambient spherical model and $N_i$ the block models over the
same local field. Fix an identification $d$ of the disjoint union of the
block coordinates with the ambient coordinates. The following criteria
express the parts of the local induction calculation needed to pass from
matrix coefficients to Euler polynomials.

* `HasKPLeviBlockCoefficient` asks that a block coefficient have the same
  compact means as a normalized lattice function for a tuple representing
  the block parameter. In `hasKPLeviBlockCoefficient_of_standardParameter`
  the coefficient is computed with a fixed vector $x$ and any functional
  taking value one at $x$. Under the tame hypotheses, standard generation,
  admissibility, a spherical line and the specified central character,
  `exists_kpLeviSeries_corner` supplies a principal series with equal
  corner character. Evaluation at the identity gives its lattice function.
  `KPSameCompactMeans.of_corner_eq` compares the two coefficients.
* `HasKPLeviProduct` expresses the ambient coefficient as
  $a(g)\prod_i\varphi_i(t_i(g))$ with $a(1)=1$ and $t_i(1)=1$. It
  requires right invariance and the realization of left compact translations
  in each block for products in which any subset of the factors is replaced
  by semi-spherical functions. For a product of semi-spherical functions it
  also requires semi-sphericity and compatibility of a single coordinate
  power translation with the corresponding block translation. The scalar in
  that rule is the ambient half modulus divided by the block half modulus,
  as suggested by normalized parabolic induction. These are hypotheses on
  the evaluation maps, including any support restrictions in the weight.

`HasKPLeviProduct.cosetSums` applies `KPSameCosetSums.of_levi` to the
block comparisons. In the replacement product the power translation in
block $i$ contributes its tuple entry times its half modulus. The latter
cancels the denominator in the transformation rule. The resulting law on
all coordinate powers gives the full lattice law for `kpLeviTuple d z` by
`hasKPLatticeCoefficient_of_levi`.

`HasKPLeviProduct.eulerPolynomial` deduces the product formula whenever
agreement in right coset sums with a lattice function determines the
ambient parameter. `kpCoverStandardParameter_levi_eulerPolynomial`
specializes this argument to the tame cover using
`kpCoverStandardParameter_of_cosetSums`. The last step rearranges the
linear factors of the tuple by `kpLeviTuple_eulerPolynomial`. The result
is conditional on the coefficient and transformation hypotheses and
does not construct a parabolic induction model.
