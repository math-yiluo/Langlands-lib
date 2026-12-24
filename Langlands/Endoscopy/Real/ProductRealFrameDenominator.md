# Comparing the coordinate denominator with the Weyl denominator

For a frame $F$, `values b` gives the list $t$ of coordinate values at the Cartan point $b$. For $y=(b,z)$ on the rho cover, `coverFactor y` is the unit

$$
  a(y)=z\Big/\prod_j t_j^{j+(N_O\bmod 2)}.
$$

`weightLift_values` evaluates the lifted character of an integral weight $e$ at $y$ as $a(y)\prod_j t_j^{e_j}$, by expanding `weightLift` in `ProductRealSpectrum` and evaluating the character products.

Assume `IsConnectedRealPoints`, a connected compact Cartan and a positive system. `roots_values` identifies the product of the factors $1-\xi_\alpha(b)^{-1}$ with `roots t` of `ProductRealCartan`. Indeed, connectedness writes $b$ as a Cartan exponential. The exponential formula for root characters on one-dimensional root spaces and the two frame evaluation laws identify the root characters as $t_j^2$ for long roots and $t_j t_i$, $t_j/t_i$ for the paired roots. Reindex the product by the frame bijection and identify the smaller indices at $j$ with the strict initial interval below $j$.

By `denominator_eq` in `ProductRealDenominator` and cancellation of the half-sum monomial, `weylDenominator_values` gives

$$
  \Delta(y)=a(y)\operatorname{denominator}(t).
$$

Lifting a regular Cartan point to the cover and using nonvanishing of the Weyl denominator proves `denominator_values_ne`. Regularity here is `RealReductiveGroup.IsRegular` on the underlying group element.
