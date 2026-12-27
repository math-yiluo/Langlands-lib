# Detecting the comparison character by singular transfer

Use a finite product of nonsplit real quadratic tori. For each coordinate $i$, choose a non-norm $u_i$, ambient Haar measure $\mu_i$, torus measure $dt_i$ and regular orbital measures satisfying `CompatibleOrbits` with these choices. Use `realLambda` with parameter $a_i$ and pinning parameter $t_i$. The regular sampling set $S$ can couple the coordinates. All samples are regular at every coordinate. Take distinct tuples $z_j$ central at every coordinate, with the independently measured Jordan orbits of `RealProductOrbits`.

## The two coefficient criteria

Choose root lifts of the samples and central tuples. For a target coefficient vector $c$ write $P(c)$ for `rootCoefficients`. With $w_j$ the product of `liftSign` at the root lifts over $z_j$, $K_i$ the local `Cone.factor` and $s_{ji e_i}$ the chart mass of the measured Jordan orbit of sign $e_i$, its entries are

$$P(c)(j,e)=c_j w_j\prod_i\frac{e_i K_i}{s_{ji e_i}}.$$

`genuine_iff` says that simultaneous interpolation for the genuine regular rows with Jordan coefficients $p$ and target coefficients $c$ holds exactly when $p=P(c)$ and $z_j\in\overline S$ for every $j$ with $c_j\ne0$. Indeed, `root_eq` applies `transfersRoot_iff_eq_realGenuineTransfer` and `testTransfer_regular` in each coordinate, identifying the lifted rows required in `lifted_orbital_iff` from `RealProductLift`.

Choose lifts in the fibre product over the same points, with smooth auxiliary characters and the `IsChi` and root parameter identities of `RealProductComparison`. Let $M_j$ be `character` at the chosen pair of lifts over $z_j$. Then `auxiliary_iff` has the same closure condition with $p=P((c_j M_j)_j)$. This follows from `comparison_iff` because $M_j$ is a unit.

## When the same coefficients work

Assume also that each $dt_i$ is Haar. `rootCoefficients_injective` recovers every $c_j$ from the all-positive sign pattern. Each $w_j$ is a unit, every chart mass is nonzero, and `real_factor_ne_zero` ensures the same for each $K_i$.

Given genuine interpolation, `same_coefficients_iff` proves that auxiliary interpolation with the very same source and target coefficients holds if and only if $M_j=1$ for every $j$ with $c_j\ne0$. Injectivity reduces equality of the two coefficient arrays to the equations $c_j=c_jM_j$. The conclusion tests the finite product character on the given support. It makes no assertion about its value away from that support or about a product over all places of a number field.
