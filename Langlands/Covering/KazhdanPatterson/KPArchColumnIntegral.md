# Column integration under powering of singular squares

This module derives a change of variables for one complex column from
`KPArchPowerJacobian` and `KPArchRankOneSpectrum`. It uses Lebesgue measure
on each complex coordinate.

Fix a positive integer $n$, distinct positive $x_1,\ldots,x_k$ and a nonzero
complex diagonal entry $a$. For $v\in\mathbb C^k$, `columnSpectrum x a v`
is the increasingly ordered spectrum $u$ of

$$\operatorname{diag}(0,x)+(a,v)(a,v)^*.$$

The weight `columnWeight n x u` is $n^k W_n(u)/W_n(x)$, with the pair
product $W_n$ from `KPArchPowerJacobian`.

`integral_columnSpectrum_pow` compares two measurable complex-valued functions
$F,G$ of a complex column. Suppose that whenever $v,w$ give the spectra
$u,u^n$ for the data $(x,a)$ and $(x^n,a^n)$ respectively, with $u$ strictly
increasing and positive, one has

$$F(v)=\frac{n^k W_n(u)}{W_n(x)}G(w).$$

Then $\int F(v)\,dv=\int G(w)\,dw$. These are Lean's total Bochner integrals.
The theorem establishes equality without asserting integrability.

## Proof

For $P>0$, the map $y\mapsto y^n$ carries `columnDomain x P` bijectively
onto `columnDomain (x ^ n) (P ^ n)`. Order and positivity of the completed
spectrum are preserved and reflected. Factoring each difference of powers
shows that every squared column coordinate is rescaled by a strictly
positive factor, and positive real roots give the inverse.

The squared-modulus maps from this common domain to the positive orthant
are bijections by `columnSquares_bijOn`. The domain is measurable by its
finite list of inequalities. Apply the change of variables formula
`integral_image_eq_integral_abs_det_fderiv_smul` to both maps. Their absolute
Jacobians differ by `columnWeight` by `columnSquares_pow_jacobian`, giving
`integral_columnSquares_pow`.

For complex coordinates, the argument for `map_column_normSq_volume` adapts
the disk and product measure computation in
`Langlands.Shimura.Unitary.HarrisBallRadialOrthant`. The inverse image of
$(-\infty,b]$ by $|z|^2$ is empty for $b<0$ and a closed disk of area $\pi b$
otherwise. Taking products gives the pushforward $\pi^k$ times Lebesgue
measure on the positive orthant. In `integral_complex_column_pow`, comparison
on every pair of corresponding fibres and positivity of the weight imply
that each integrand is constant on its own positive fibres. Evaluate it
there on the measurable section of positive square roots. This gives the
same factor $\pi^k$ on both sides and discards only a null set.

Finally take $P=|a|^2\prod_i x_i$. The spectral identification
`gramUpdate_orderedSpectrum` gives $u$ and $u^n$ on the paired fibres, so
the stated comparison suffices.
