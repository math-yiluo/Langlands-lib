# Holomorphy of the absolutely convergent Jacquet integral

For the Jacquet functional of AGIKMS v3 §1.8, p. 27, take a smooth flat section along the affine parameter line $\nu+z\delta$. The direction $\delta$ can be complex. `Flat.analytic_jacquet` shows that the scalar integral is holomorphic on any open set $A$ of absolute convergence. This establishes the initial holomorphy used in continuation. It assumes integrability on $A$ and gives no conclusion outside $A$.

`Flat.exponential_integrand` applies the height formula for `flatTransport` to the common compact restriction. At $g=n^{-1}w$ the value of the section is multiplied by $\exp(-z\delta(H_P(g)))$ relative to the section at zero. The inducing functional is complex linear and the inverse character is fixed. Thus for each $n$ the scalar integrand has the form $\exp(za)b$ of `ExponentialSlices`, with $a,b$ depending on $n$.

The estimate in `ExponentialSlices.majorant` uses a closed square centered at a point of $A$, small enough that all its vertices belong to $A$. For fixed $a$ the real part of $za$ is a real linear function of the two coordinates of $z$. Choose the signs of the corner coordinates using the signs of $\Re a$ and $-\Im a$. The norm on the inscribed disk is bounded by the sum of the four norms at the corners. This sum is integrable independently of the choice of corner at each integration variable.

`ExponentialSlices.analytic_integral` extends the family by zero outside $A$ to meet the measurability hypothesis of `Langlands.Analysis.dominatedHolomorphicIntegral`. On $A$ the slices are differentiable and have the local bound just proved. The integral is therefore complex differentiable on the open set and hence analytic there.
