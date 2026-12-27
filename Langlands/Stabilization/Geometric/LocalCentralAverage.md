# Central equivariance by finite averaging

This is a method for choosing representatives in the height model of
almost compact tests in Arthur, *A stable trace formula III. Proof of the
main theorems*, §3, p. 28. The argument is internal to the height model.
It applies when prescribed values can be preserved by normalized central
translations and averaging.

For a height chart $D$ on $M$ with linear part $L$, a subgroup $Z$ and a
character $\zeta$ of $Z$, put
$$
 T_z f(x) = \zeta(z) f(zx).
$$
The fixed functions transform by $\zeta^{-1}$. The set `centralTwist.orbit`
consists of the distinct functions $T_z f$ for $L(z)=0$.
`finite_orbit` proves finiteness if $f$ is bi-invariant at a compact open
level, $\zeta$ is locally constant, and some compact subset of $Z$ gives
all the translates in this orbit. Indeed, $z\mapsto T_z f$ is locally
constant as a map into the space of functions. Near $z$, the character is
constant and $wz^{-1}$ lies in the level, which works simultaneously at
all $x$.

`average_fixed` shows that every zero-height twist permutes this finite
set and fixes its arithmetic mean. For such a fixed function $g$,
`extend` sends $x$ to $T_{w(x)}g(x)$ where $w(x)x$ has the height selected
by `selectedHeight` from the orbit of $D(x)$. Two choices of $w$ giving
the same shift give identical translates of $g$. This proves equivariance
and shows that on each height fibre one can use a single translate.

Finally `exists_equivariant` assumes $Z$ is central and uses this method
for a property $P$ of functions, true of all the twists of $f$ and
preserved by nonempty finite averages. On each fibre the result agrees
with a function satisfying $P$, since a twist of the mean is itself a
mean of twists. All these functions share the original level. Intersecting
that level with the height kernel gives a common level for the equivariant
function. To conclude a property of its orbital values from the fibrewise
agreement, one must additionally know that the values in question depend
only on the corresponding height fibre.
