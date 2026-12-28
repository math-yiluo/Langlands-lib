# Signed interpolation weights for elliptic frequencies

Let $k$ be strictly decreasing and positive on $\operatorname{Fin}(m)$. Extend it by zero on the last plane. Write $x_i$ for the squares of the extended frequencies, $s_i=(-1)^{\mathrm{position}(i)}$ and
$$
b_i=\prod_{j\ne i}(x_i-x_j).
$$
`EllipticCorner.denominator` is $b_i$. The sign result `product_sign` gives $s_i b_i>0$. The `amplitude` is the positive square root of $1/(s_i b_i)$. The vector `seed` has this amplitude on the left axis and $s_i$ times the amplitude on the right. Thus the product on opposite axes is $1/b_i$ by `seed_mul`.

These are the interpolation weights suggested by `EllipticCorner.isolate`, which recovers individual masses from moments in the corner calculation. Here the construction goes in the other direction. `node_injective` follows from `order` and injectivity of position. Applying Mathlib's `Lagrange.coeff_eq_sum` to $X^n$ for $0\le n\le m$ gives `interpolation_moment`, namely $\sum_i x_i^n/b_i$ equals the coefficient of $X^m$ in $X^n$.

Write $a$ for `seed` and $\lambda$ for `EllipticAxes.frequency`, taking the values $-\mathrm i k_i$ and $\mathrm i k_i$ on opposite axes. For $0\le n\le 2m$, `seed_moment` proves
$$
\sum_j a_j a_{j^{\mathrm{swap}}}\lambda_j^n=
\begin{cases}2(-1)^m&n=2m,\\0&n<2m.\end{cases}
$$
Odd powers cancel in each pair. For even powers `frequency_pow` reduces the sum to twice the interpolation moment with the sign from the imaginary frequencies. These moments control pairings of successive powers of the diagonal frequency matrix applied to the seed.
