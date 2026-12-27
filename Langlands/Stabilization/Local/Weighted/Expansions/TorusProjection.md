# A criterion for a torus projection and its kernel

This is the scheme-theoretic step underlying the connected kernel argument
in Mœglin–Waldspurger, volume I, III.2.2 (2)–(3), pp. 323–324. For the
norm construction the first set of coordinates comes from the target
and the second set consists of the free coordinates of the equations.

Let $K\subset\Omega$ be a field extension. Let $X$ be a group-valued
functor on commutative $K$-algebras with underlying set functor
corepresented by $B$, and let $q$ map it naturally to the unit coordinates
indexed by a finite set $I$. Suppose that, on every $\Omega$-algebra $R$
with compatible $K$-algebra structure, there is a multiplicative equivalence
$$
 c_R:X(R)\simeq (R^\times)^{I\sqcup J}
$$
for a finite set $J$. Require compatibility with coefficient maps respecting
$\Omega$ and agreement with $q$ on the $I$ coordinates.

`TorusProjectionStatement` concerns the group scheme $G$ constructed from
$X$ and the resulting morphism $\pi$ to the Laurent group scheme on $I$.
It asserts that $G$ and the scheme-theoretic kernel of $\pi$ are tori
in the sense of `GroupScheme.IsTorus`. After extension to $\Omega$, the
map on points is surjective for every test scheme over $\Omega$. The
statement makes no surjectivity claim on $K$-rational points.
