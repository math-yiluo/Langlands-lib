# Polynomial evaluation commutes with affine jet truncation

`Langlands.AffineJet.polynomialTruncation` proves both clauses of
[`PolynomialTruncationStatement`](../AffineJet.md). The proof uses the
coefficient description of `jetPolynomials` over arbitrary commutative rings.

Fix a ring map $\varphi:k\to K$ and an arc $x:J\to K[[X]]$. Let $e$ evaluate
the jet variables $T_{j,r}$ at the coefficients $[X^r]x_j$ for $r<N$,
acting on constants by $\varphi$. Applying `PowerSeries.map e` to the
universal input series gives a tuple $y$ with
$$
y_j=\sum_{r<N}[X^r]x_j\,X^r.
$$
The coefficient calculation in `eval_jetPolynomials` shows that
$X^N\mid y_j-x_j$ by `PowerSeries.X_pow_dvd_iff`.

Since `PowerSeries.map e` acts coefficientwise, evaluating an output jet
polynomial at the jet of $x$ amounts to taking the corresponding coefficient
after this map. `MvPolynomial.eval_map` and `MvPolynomial.eval₂_comp_left`
move the map inside polynomial evaluation. On the original coefficients,
the composite with the inclusion into series over the jet polynomial ring
is `PowerSeries.map φ`. On the variables it gives $y$.

The auxiliary lemma `eval₂_congr_dvd` shows that replacing $y$ by $x$
changes each polynomial value by a multiple of $X^N$. In fact, for any
common divisor of the input differences, the claim follows by induction
on the polynomial. Constants give zero difference, addition uses `dvd_add`,
and multiplication by a variable uses `dvd_mul_sub_mul`. Thus all output
coefficients of degrees below $N$ agree, again by `PowerSeries.X_pow_dvd_iff`.
This proves the coefficient-extension formula. Taking $\varphi$ to be the
identity and applying function extensionality gives the `evalJet` formula.
At level zero there are no output coordinates to check.
