# Pure coefficients on a smooth source

Let $X$ be smooth of pure dimension $d$ over a finite field $k$, separated
and of finite type. Fix $\ell$ invertible in $k$ and an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$.

`SmoothPurityStatement` makes three assertions.

* Let $P$ be a lisse Weil sheaf. Suppose the local Frobenius eigenvalues
  at each closed point $x$ have absolute value
  $|\kappa(x)|^{w/2}$ under $\iota$. Then $P$ in degree zero satisfies
  `WeilPure ι w`.
* On the arithmetic scheme $X$, the tensor unit in `Db` satisfies
  `ArithmeticPure ι 0`.
* For any proper $k$-map $f:X\to Y$ with $Y$ separated of finite type,
  $Rf_*$ preserves bounded constructibility and $Rf_*\mathbf 1_X$ satisfies
  `ArithmeticPure ι 0` on $Y$.

Smoothness concerns the structure map of $X$ to the field. The proper map
$f$ may have singular fibres. The last assertion is a weight bound in both
directions for the direct image complex itself. For the perverse cohomology
objects a further compatibility of weights with perverse truncation is needed.

These are internal consequences of the smooth duality formula
$D_X P\simeq P^\vee(d)[2d]$, realization of the unit as the constant Weil
sheaf and `ArithmeticWeightsStatement`. Compare Beilinson, Bernstein and
Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §§5.1.8 and 5.1.13,
pp. 126–128, in the conventions of [WeilWeights](WeilWeights.md).
