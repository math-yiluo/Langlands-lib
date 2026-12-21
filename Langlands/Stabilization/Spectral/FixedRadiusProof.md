# Proof of the fixed-radius summation step

`fixedRadius` proves `FixedRadiusStatement`. Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
pp. 1205–1206, describe the discrete distribution as a sum of the
height-zero coefficients $I_\nu(c^V,0,f_V)$ over pairs $(\nu,c^V)$
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The theorem restricts this indexing to any fiber $r(\nu)=t$ for a
supplied radius function $r$. It assumes `NormalizedDiscrete.LabelTraceBound`
for the image of the supplied set of pairs to obtain absolute convergence.
The normalization of the virtual trace and the integration measure are
unchanged throughout.

First, `awayHeckeValue_injective` recovers the outside Hecke character.
Equality of the extended values gives equality on each double-coset
function by evaluation inside the away subgroup. The theorem
`span_doubleCoset` and linearity extend this equality to the full level
Hecke algebra. Together with equality of the first coordinates this
proves `heckeLabel_injective` independently of the trace bound.

For a label $s$, `coefficient_zero` removes the external phase. The
triangle inequality bounds the norm of the coefficient by the integral
of the norm of the virtual trace. Writing $T_s(p)$ for that trace, we get
$$
  \left\lvert\int T_s(p)\,dp\right\rvert \le \int |T_s(p)|\,dp.
$$
The right side is summable in $s$ by the second conjunct of
`LabelTraceBound`, so comparison proves absolute convergence on the
whole image.

The auxiliary argument `sum_fiber` restricts this family along the
injection from labels of radius $t$ to the full image. Completeness of
$\mathbb C$ gives summability on the fiber and hence `HasSum` with the
value of its `tsum`. The original pairs of radius $t$ map bijectively
onto this fiber by injectivity and the definition of the image.
Transport along this bijection gives absolute convergence and `HasSum`
on the pairs with the same value, precisely `atRadius`.
