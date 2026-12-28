# Integral rational double cosets as local Frobenius orbits

`RationalChart` relates the rational action in a `LieSumData` to a geometric
action of $G$ on $X$ with Frobenius $F$ on $G$ and $\sigma$ on $X$. Write
$x$ for the fixed base point, $e:J\to G$ for the embedding onto its
stabilizer, $H$ for the rational group, and $u:H\to G$ for the map into the
fixed group. A subgroup $K\le H$ maps onto the fixed integral level $L^F$.
The equivariant injection $\ell$ identifies the rational Lie space with
the fixed points of $X$. The distinct rational orbits with representatives
$y_c$ exhaust the rational points of the geometric orbit of $x$, and
$b_c^{-1}x=\ell(y_c)$ for given transporters $b_c$. An $L^F$-invariant
geometric lattice pulls back to the unit test $U$ of the rational data.
These comparisons on points are hypotheses of the construction.

`orbits` constructs the `LocalOrbits` list in `RestrictedOrbits`. Its
labels are pairs consisting of $c$ and an integral double coset
$$
 d\in H_{y_c}\backslash H/K,\qquad h_d^{-1}y_c\in U,
$$
where $h_d$ denotes the chosen representative of $d$. The corresponding
coset is $b_c u(h_d)L^F$. Its defect is that of $b_c$ because $u(h_d)$ is
fixed. The defect belongs to $e(J)$ by `fixed_iff`, which identifies
$gF(g)^{-1}\in e(J)$ with fixedness of $g^{-1}x$. The proof uses the fact
that $g^{-1}x=h^{-1}x$ precisely when $g,h$ differ by a left multiplier from
$e(J)$.

For coverage, write a fixed $g^{-1}x$ as $\ell(h^{-1}y_c)$ and take the
double coset of $h$. Replacing $h$ by its chosen representative changes the
image only by a right level correction on $g$. The lattice test therefore
holds for the chosen representative and the two geometric cosets differ by
left translation from $e(J)$. Conversely an equality up to such translation
gives an element of $L^F$, hence some $k\in K$, relating the two samples.
By injectivity of $\ell$ this gives $(h_d k)^{-1}y_c=h_{d'}^{-1}y_{c'}$.
Distinctness gives $c=c'$, and $h_{d'}(h_d k)^{-1}$ stabilizes $y_c$,
which gives $d=d'$.
