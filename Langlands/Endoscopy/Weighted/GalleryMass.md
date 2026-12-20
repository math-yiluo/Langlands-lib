# Positive mass from successive height ratios

`GalleryMassStatement` isolates a step in the analysis of the weight of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196. It uses the fixed weight and successive
chambers of Arthur, *The local behaviour of weighted orbital integrals*,
§3 (3.3)–(3.8), pp. 237–239, and §4 (4.1)–(4.3), pp. 240–241. The
conclusion concerns the measure on which a corrected norm lies between
two fixed positive bounds. The module states this implication without
proof. It assumes the identities on the individual radicals and the
common ambient normalization. No assertion of adjacency in a root
system or existence of representations is included.

A `HeightGallery` gives positive continuous functions $v_0,\ldots,v_m$
on $G$. The intended functions are exponentials of the negative of one
linear form evaluated on the Iwasawa heights of successive chambers.
Left translation by an element of $H$ has a common positive multiplier,
so the consecutive ratios descend continuously to $H\backslash G$.
Write $Δ(t)=t-t^{-1}$. On that quotient use the factors

$$
 r_i(b,Hg)=\|Δ(χ_i(b))\|^{d_i}\frac{v_{i+1}(g)}{v_i(g)},
 \qquad 0≤i<m.
$$

`adapted` for the parabolic at $i$ requires $v_i(n)=1$ on its radical
and a common multiplier relating all $v_j(\iota(m')nk)$ to $v_j(n)$.
Consequently the ratio in $r_i$ is just $v_{i+1}(n)$ there. The `step`
hypothesis specifies this corrected expression in the coordinates
after the commutator substitution. Its chart formula is
`RankOne.PolynomialRatio` for pole order $k$ and real exponent $s$
with $d_i=ks$. The single root parameter tends to one avoiding one.
`RankOne.RatioLimitStatement` then gives a positive finite limit almost
everywhere, also after scaling the product measure by the volume of
the compact subgroup. With the local finiteness hypothesis this yields
`ParabolicMotion.factor` for $r_i$.

On the reference chart the product of the ratios telescopes to
$v_m(g)/v_0(g)$, which is $v_m(n)$ by `adapted` at zero. The `terminal`
identity identifies this with the raw norm $W_b$ in the reference
coordinates on a measurable region $K$ of finite positive measure.
This gives `onRegion` for the product, including the scalar factors.
`ParabolicMassStatement` thus applies with the prescribed common
ambient points, orbit measure and Jacobian. It gives `PositiveMass` for
$W_b\prod_i\|Δ(χ_i(b))\|^{d_i}$ on $K$. If $m=0$, the product is one
and the terminal height on the initial radical is itself one.
