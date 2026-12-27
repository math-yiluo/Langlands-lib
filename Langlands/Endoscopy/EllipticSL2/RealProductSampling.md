# Simultaneous regular sampling on real norm-one tori

Consider the real tori $T_i$ of norm one in $\mathbb R[\eta_i]$ with $\eta_i^2=d_i$ and $d_i$ nonsquare. `regularLocus` consists of the tuples with every imaginary coordinate nonzero. This page gives two constructions of regular samples for the interpolation criteria of `RealProductOrbits` and `RealProductCriterion`.

## Rational curves through prescribed centres

For $z\in\prod_i T_i$, `diagonal` uses a single $q\in\mathbb Q$ in all coordinates,

$$D_z(q)_i=z_i\,\frac{1+q\eta_i}{1-q\eta_i}.$$

`lineUnit` is the numerator, a unit by `cayley_den_ne_zero`. Applying `hilbertPlane_apply` to it gives the coordinates of `cayley` in `TorusExtension`. Thus `diagonal_hilbert` computes the whole curve by multiplying any quadratic unit lift of $z$ by these units and projecting by `hilbert`, the product of $x\mapsto x/\bar x$.

When each $z_i$ has zero imaginary coordinate and $q\ne0$, the imaginary coordinate of $D_z(q)_i$ is $\operatorname{Re}(z_i)\,2q/(1-d_i q^2)$ and is nonzero. The curve converges jointly to $z$ as $q$ tends to zero through nonzero rationals by continuity of the Cayley maps. Hence `rationalSamples z`, the union of these punctured curves for a family $(z_j)_j$ of central tuples, lies in the regular locus and has each $z_j$ in its closure.

For finite products and a finite injective family of centres, `orbital_rational_iff` applies `orbital_iff` with these samples. For the chosen Jordan measures, ambient Haar measures, torus measures, scalars $L_i$ and pinning parameters $t_i$, joint interpolation holds precisely when the Jordan coefficients are `weights` of the central coefficients with local factors `factors μ dt L t`. `genuine_rational_iff` gives the corresponding criterion `rootCoefficients` for any lifts of the samples and centres to the root covers, with non-norm orbit parameters and compatible regular orbital measures. In each case the closure condition follows for every index, independently of the coefficients.

## Dense families of quadratic units

For finite products the regular locus is open by continuity of the imaginary coordinates. It is dense by `dense_pi` and `dense_regular`. The product Hilbert map is continuous and surjective coordinatewise. Consequently `dense_hilbert_regular` shows that the image of any dense set of quadratic unit tuples, restricted to the regular locus, is dense in the product of tori. This separate density assertion places a hypothesis on the units. The rational curve argument needs only approximation at the designated centres.
