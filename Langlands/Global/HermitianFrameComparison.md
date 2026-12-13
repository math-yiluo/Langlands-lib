# Comparison on a diagonal line plus a hyperbolic plane

Let $B$ be a finite-dimensional simple rational algebra with involution $\sigma$ of the second kind. For a symmetric element $a$, use the form
$$
Q_a(x,y,z)=\sigma(x)a x+\sigma(y)z+\sigma(z)y.
$$
This is the three-coordinate form behind the diagonal and isotropic comparisons in Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), §§53–54. The module specializes the comparison in `HermitianRationalLevel` to this form and the box of `HermitianFiniteTest`.

## Dimension and scaling

The image of $\sigma-1$ is the skew subspace, since a skew element $x$ is the image of $-x/2$. Its kernel is `rationalLevels`. For a central $z$ moved by $\sigma$, the element $z-\sigma(z)$ is a nonzero central skew element. The center is a field, so multiplication by this element gives injections in both directions between the symmetric and skew subspaces. Rank-nullity and `rationalSkew_baseChange_real` now show that the dimension of $A=\mathbb R\otimes_{\mathbb Q} B$ is twice the real skew dimension $d$. In particular $d>0$.

`realLineValue` is $\sigma(x)a x$ over the reals. The involution reverses multiplication and fixes $a$, so the value is symmetric. Scaling the input by $r$ multiplies the value by $r^2$. With skew parameter space `realSkew` and free coordinate $A$, the chart power is $d+2d=3d$, half the dimension of $A^3$.

## Conditional comparison

`frameSum` uses this power in `chartLevelSum` with the finite box discrepancy $(m_i-c)\nu_i(\mathrm{frameBox}\ L)$ at each rational level. The free and skew coordinates have additive Haar measures and the unit coordinate has a left invariant measure. Assume that the finite measures on triples are concentrated on their respective fibers, with the two relevant box masses finite and their representatives in the supports. Here “finite” refers to the finite places. Assume also the real test normalization, compact level support, continuity and nonvanishing at zero as in the rational comparison.

`masses_eq_of_frameSum` deduces $m_a=m_0=c$ from a uniform bound on `frameSum` over positive real dilations and all real modulations. The proof uses `frameWeight_compact` for the support hypothesis, then recovers the two equalities by positivity on the box. It does not establish the uniform bound or identify these numbers with particular adelic quotient masses.
