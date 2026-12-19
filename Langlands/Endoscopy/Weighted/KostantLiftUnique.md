# Identifying a normalized lift to the Kostant slice

`Langlands.Endoscopy.Weighted.kostantBigCell_of_lifts` reduces the conclusion
of `KostantBigCellStatement` at a regular Cartan point to two unipotent
conjugations. It uses the split toral centralizer and slice theorems of
`Langlands.Ngo` and the opposite subgroup intersection theorem of
`Langlands.GroupScheme.Dynamic`. All arguments take place over the given
field in `GoodCharacteristic`.

Write $H$ for `z.vector`, $e$ for `principalPlus p` and $f$ for
`principalMinus p`. Suppose $v\in U^-(k)$ takes $H$ to $H+f$ and
$u\in U^+(k)$ takes $H+f$ to $f+c$, where $c\in\ker(\operatorname{ad}e)$.
Then $\operatorname{Ad}(uv)H=f+c$ belongs to `InKostantSlice p`. Indeed,
scalar extension along the identity of $k$ fixes $f$ and $c$, and $c$
belongs to the span in the slice definition as one of its generators.

For a prescribed Kostant value $Y$, take the characteristic map $\chi$
from `IsKostantValue`. By `IsCharacteristicMap.adjoint_eq` the conjugate
has the characteristic of $H$, hence that of $Y$. The section $\epsilon$
provided by `kostantSection` makes $\epsilon\circ\chi$ the identity on
the slice. Applying this to the two points proves equality by injectivity
of `Lie.vectorPoints`. This is `IsKostantValue.eq_of_adjoint_mem`.
Consequently the same $u$ takes $H+f$ to $Y$ and $uv$ is a normalized lift.

## Uniqueness at any common target

`IsNormalizedKostantLift.unique` only uses regularity of $H$ and the
normalizations of two transporters with the same target. For $g=uv$ and
$g'=u'v'$ with $u,u'\in U^+(k)$ and $v,v'\in U^-(k)$, the quotient
$t=g^{-1}g'$ fixes $H$. The root differentials at $H$ are all nonzero,
so their product is a unit by `RegularCartan.discriminant_unit`.
Thus `toralCentralizer` puts $t$ in the torus, which is the centralizer of
the positive cocharacter by `SplitPinning.centralizer_positiveGm` and also
of its opposite. In particular $t$ belongs to both dynamic parabolics.

The equation
$$
 u^{-1}u'=v t (v')^{-1}
$$
places the left side in $U^+(k)\cap P^-(k)$, so $u=u'$. Now
$t=v^{-1}v'$ belongs to $U^-(k)\cap P^+(k)$, so $t=1$ and $g=g'$.
Both intersections are trivial by
`Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic`, applied to
the two opposite cocharacters. This argument imposes no intermediate
value condition on either factorization.
