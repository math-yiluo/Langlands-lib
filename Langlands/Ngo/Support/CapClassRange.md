# Lifting a class from a geometric homology map

The proof of Corollary 7.5.4 of Ngô, *Le lemme fondamental pour les
algèbres de Lie* (p. 124), uses a lift up to isogeny from an abelian
variety into the acting group. For the comparison of cap operators in
§7.7 (pp. 129–130) one must also locate the resulting classes in the
Tate space. `CapClassRangeStatement` isolates a fact about that image
which applies to an arbitrary map of complexes on the geometric point.

Write $Y=\operatorname{Spec}R$ for a strictly henselian local scheme
with Noetherian underlying space and closed point $y$. Let $h$ be a
map to $Y$ from the spectrum of an algebraically closed field $K$ of
characteristic different from $\ell$. Assume a natural identification
of the fibre functor at $y$ with pullback by $h$ followed by the field
fibre functor. Fix any natural isomorphism $e$ from the stalk in degree
$-1$ to the degree $-1$ functor `pointDbGrade` after derived pullback.

For a bounded constructible complex $H$ on $Y$, a complex $P$ in the
same category over $K$, and maps
$$
\mathbf 1[1]\xrightarrow{b}P\xrightarrow{l}h^*H,
$$
there is a class $a:\mathbf 1[1]\to H$ pulling back to $l\circ b$
with the prescribed unit and shift comparisons. Its stalk value under
$e_H$ is the image under $l$ of some element $w$ in degree $-1$ of
$P$. The assertion leaves the choice of coordinates on that degree
open. In particular it requires no normalization of $e$ on the unit.
