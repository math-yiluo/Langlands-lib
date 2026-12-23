# From Iwasawa heights and single walls to height galleries

`RaoHeightsStatement` relates the Iwasawa height convention of the
modified weights in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195, to the adjacent ratios of
Arthur, *The local behaviour of weighted orbital integrals*, §3 (3.3)–(3.8),
pp. 237–239, and §4 (4.1)–(4.3), pp. 240–241. It states two conditional
implications. The individual rank-one polynomial calculations are inputs.

## Common translations

`IwasawaHeights D Φ a P h` takes continuous height functions $h_U(g)$
on the group for the chambers $U$ of the Levi space $a$. For each $g$ the
negatives form a positive orthogonal set. The reference chamber $P$ has
height zero on the radical in the parabolic chart $D$. Left multiplication
by a Levi element adds a vector independent of $U$ and $g$. Right
multiplication by the specified compact subgroup preserves every height.

`IwasawaWeightStatement` gives the two invariances of the twisted weight
after the symmetric shift `modified` by any signed parameters along roots
in $Φ$. Indeed the shift preserves the common translation law. By
[RootWeight](RootWeight.md) the modified family is a family in Arthur's
sense, so the ray formula in [ChamberWeight](ChamberWeight.md) applies
before and after translation with the same untranslated heights.

## One wall and the product

Fix the reference motion $Q$, target chamber $T$, real linear form $μ$ and
$s>0$. The listed roots $α_i$ are absent from $P$. Write $a_i$ for their
restrictions to $a$, $c_i$ for their real coefficients and $q(i)$ for the
labels of their reduced characters $ψ_{q(i)}$. The $ψ_j$ avoid one at all
generic positions. The target orders are natural numbers satisfying

$$
 o_j=μ\left(\sum_{q(i)=j,\ α_i\in T} c_i a_i\right).
$$

`AdjacentHeights` concerns any adjacent pair $U,V$ for which the leaving
roots lie in $P\setminus T$ and the entering roots in $T\setminus P$.
The listed entering roots must share a label $r$ and their total pairing
with $μ$ must be a natural number $d$. A motion $N$ in the earlier chamber
uses the same Levi embedding, compact subgroup, ambient quotient measure
and moving point as $Q$. It satisfies the local finiteness condition of
[ParabolicMass](ParabolicMass.md) and $h_U=0$ on its radical.
`ParabolicMotion.WallRatio` asks for a measurable function on the marginal
in the changed variables satisfying `RankOne.PolynomialRatio` with pole
order $k$ and real exponent $s'$ such that $ks'=d$. Pulled back through
the parabolic change, it equals

$$
 \|ψ_r(b)-ψ_r(b)^{-1}\|^d \exp(-μ(h_V(n))/s)
$$

eventually in the parameter and almost everywhere in the original
product coordinates, with $n$ the original radical variable.

`IwasawaGalleryStatement` supplies a [height gallery](GalleryMass.md)
adapted to $Q$ at the start, the individual motions with the common
ambient measure and point, and the step identities. The sum of the step
orders with label $j$ is $o_j$. The terminal value raised to the power
$s$ equals $\exp(-μ(h_T(g)))$ for every $g$.

To see the mechanism, follow a [chamber path](RaoChambers.md) and take
$v_U(g)=\exp(-μ(h_U(g))/s)$. The quotient stabilizer lies in the Levi by
`ParabolicMeasures.e` and `he`, so the multiplier for its left action is
common to the path. The translation laws give adaptedness at each earlier
chamber. The earlier exponential is one on its own radical, which gives
the step identity. For each label the pairing sum up to a chamber increases
by exactly the corresponding step order because no listed root leaves.
It starts at zero and telescopes to the displayed target pairing, including
when the path has length zero.
