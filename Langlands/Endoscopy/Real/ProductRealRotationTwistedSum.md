# Packet coefficients in the twisted elliptic sum

`twistedEntry` groups the terms of `EllipticSliced.expand_real` according to the assignment of signs. For target signs $t$, a compact point $u$, a natural weight $b$ and a sign assignment $y$, put

$$
 T_y(t,b,u)=(-1)^{m(m+1)/2}
    \sum_{w : w^*t=y} \operatorname{characterTerm}(b,w,u).
$$

Here $w$ ranges over `SignedOrder m`. `twistedEntry_zero` gives zero whenever $y$ and $t$ differ on the distinguished plane, since every signed order fixes that plane. This formula on all assignments avoids a choice of representatives for the quotient by the real stabilizer. The terms are the character fractions of `RealEllipticSlicedStatement`. No identification with the character of a representation of the disconnected group is asserted.

Fix reference signs $z$ with the same number of positive planes as $t$. Suppose $b$ vanishes on the distinguished plane. For any section at $t$ and any family of compact coordinates agreeing on ordinary planes with the stabilizer translates of $u$, `twistedEntry_transform` gives

$$
 \operatorname{realSum}(c,z,r,b,x)=
 \sum_{y\in\operatorname{RotationSigns}(z)}
    \operatorname{signLabel}(y/z,r)\,T_y(t,b,u).
$$

Expand the left hand side by `EllipticSliced.expand_real`. On the right interchange the sums. Each signed order contributes once, since $w^*t$ has the required number of positive planes by `realEllipticWeylSum`.

## The occurrence quotient

Fix orthogonal blocks $B$ indexed by a finite ordinal and assume existence of an ordered presentation of the parameter. `supportComponent` takes the quotient of the dual plane signs by scalar signs to the additive special occurrence quotient $\Omega$ of $B$. It uses `componentEquiv` from an ordered presentation. With discrete matching data and an oriented placement, `supportComponent_apply` computes its value using any chamber presentation by `OrderedPresentation.signs_eq`.

Let $e$ be a model chart with signs $z$. For any array $f$ on the oriented classes, `Frame.alternatingTransform` forms the sum of $f(X)$ times `alternatingPairing` at $X$ and $i\in\Omega$. Write the pairing as $p_X(i)$. Assume bijectivity of `supportSigns`, as supplied by `supportSigns_bijective` under its rotation model hypotheses. Transporting this bijection to the alternating reference signs and using `alternatingPairing_component` identifies the sum with `rotationTransform` in `supportComponent` coordinates. Its inversion formula gives

$$
 f(X)=2^{-m}\sum_{i\in\Omega}p_X(i)\,\operatorname{alternatingTransform}(f)(i).
$$

`Frame.twistedValue` uses the array $f(X)=T_y(t,b,u)$ with $y$ the signs of the support of $X$. If a target chart for the same discriminant realizes a twisted element at $u$ and the given real conjugates realize the stabilizer orders, `EllipticSum.conjugate_coordinates` gives the required agreement of ordinary coordinates. The target signature equals the alternating signature by `chart_signature` and `alternating_signature`. Consequently `Frame.alternatingTransform_twisted` identifies the transformed array at the image of $r$ with `EllipticSliced.realSum` at the alternating origin. This uses the very same coefficients as the ordinary comparison in `ProductRealRotationAlternatingPacket`.
