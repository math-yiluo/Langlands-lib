# Regrouping the rational descent sum by adelic class

Arthur, *A stable trace formula II. Global descent formulas*, (1.4), (2.8) and §6 (6.6)–(6.9), motivates regrouping the rational terms into contributions of individual adelic classes. This module proves the regrouping and the substitution rule for such contributions. It does not assume a phase or transfer identity.

`RationalFibre.AdelicImage q c` is the image of the whole localization fibre under the component and adelic conjugacy class map. `adelicRow f a` sums $f$ over the fibre of `adelicIndex` above $a$. For every $d$ mapping to $a$, `adelicRow_eq` rewrites that sum as

$$
\sum_{z\in \mathrm{AdelicallyConjugateClasses}(d_{\rm rep})}
  f\bigl(\mathrm{adelicBlockEquiv}_d(z)\bigr),
$$

where the argument of $f$ is the underlying rational index. The equivalence identifies the same fibre for any such $d$. This change of variables uses only a bijection.

For finitely supported $f$, the outer support lies in the image of its support and each inner support is finite by injectivity. `sum_adelicRow` therefore follows by summing the associated summable family fibrewise and converting all sums back to finite sums. `rationalDescentSum_adelic` applies this argument to the product of the indicator and the inner term, with finite support required only of that product.

For `O : MeasuredOrbit.MassLabel B h e`, the finite class expansion first sums to `O.values` over the rational fibre. `O.adelic_sum` then expresses the invariant elliptic coefficient as the sum of its adelic rows. `O.adelic_sum_of_eq` allows a different formula for the rows when it gives the displayed inner sum at some rational representative in each adelic class. The result includes finite support of those replacement rows.
