# Rank-one height cutoff on a split line

For an adelic group with one simple relative root $\alpha$, fix Iwasawa data
and a vector $Y$ with $\alpha(Y)>0$. The continuous `cutoffCoordinate` is
$z(x)=\alpha(H(x))/\alpha(Y)$ for the minimal parabolic height $H$.
The cutoff at $RY$ therefore requires $z(\delta x)\le R$ for every rational
$\delta$.

Assume `CommonCuspHeight` at a level $c$. For a continuous map $a$ from the
real line to the adelic group and a rational element $w$, suppose
$$
z(a(t)x)=t+z(x),\qquad z(w a(t)x)=-t+z(wx).
$$
Then `heightCutoff_split_interval` identifies the set of allowed $t$ for all
sufficiently large $R$, uniformly in $x$ in a specified compact set, as
$$
[ z(wx)-R, R-z(x) ].
$$
Its real Lebesgue measure is $2R-(z(x)+z(wx))$. This calculation isolates the
height weight that arises on integrating along a split torus direction.

The proof derives the uniformity from the common cusp hypothesis. At the
identity it bounds all rational heights above, since every height above the
level agrees with a single height. Iwasawa decomposition writes the coordinate
of $\delta x$ as the sum of that of $\delta$ and that of $kx$ for some $k$
in the fixed compact subgroup. Thus `eventually_subset_heightCutoff` puts
any compact set in the cutoff for all sufficiently large $R$.

The rational elements $1$ and $w$ force the interval bounds. Conversely, on a
bounded closed interval of parameters the compact containment result applies
to the image of the interval times the compact set of base points. This
interval can be chosen so that outside it one of the two prescribed heights
exceeds $c$, by boundedness of $z(x)$ and $z(wx)$. Every other rational
translate above $c$ then has the very same height. The two bounds suffice,
and boundedness also ensures the endpoints are ordered for large $R$.
