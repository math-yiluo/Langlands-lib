# Discriminant and Haar normalization for inversion

This specializes the orbital normalization of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`) to the
[algebraic inversion twist](InversionTwist.md). It derives the constant
and integral used in [Inversion](Inversion.md).

For any rational point $p$ of $G=\mathbb G_{m,F}$, the differential of
$\operatorname{Ad}(p\theta)$ is minus the identity. Indeed `adjoint_eq`
reduces this to inversion, and inversion on dual number points restricts to
negation on the additive Lie kernel. The Lie dimension equals the rank of
the cocharacter lattice by `IsSplitTorus.finrank_lieKernel_eq_cocharacter`.
The endomorphisms of $\mathbb G_m$ identify with $\mathbb Z$ by `gmEndEquiv`,
so this rank is one.

In characteristic zero the displacement $1-(-1)$ has zero kernel. On the
quotient by this kernel it acts as twice the identity, and the quotient
has dimension one. The determinant in `movingDet_eq` is therefore $2$.
For a nonarchimedean local field this gives `discriminant`, the equality
of `sqrtDiscriminant` and `root F` including at residue characteristic two.

Write $s:G(F)\to F^\times$ for `scalarHomeomorph`. For Borel Haar measure
$dg$ on $F^\times$, `rationalHaar dg` is $(s^{-1})_*dg$ and `scalarTests`
sends $f$ to $f\circ s^{-1}$. The change of variables through this measurable
equivalence and `scalar_conj` give convergence (`rational_integrable`) and
the identity (`rational_integral`)

$$
 \sqrt{D^{\widetilde G}(p)}\int_{G(F)} f(x^{-1}p\theta(x))\,d((s^{-1})_*dg)(x)
 = \sqrt{|2|_F}\int_{F^\times}(f\circ s^{-1})(s(p)y^{-2})\,dg(y).
$$

The left side is written on the group itself. This calculation does not
need a choice of model for the schematic stabilizer or a measure on it.
