# A common puncture with lisse neighborhoods

Let $X$ be separated of finite type over a finite field $k$, and let
$p:Y\to X$ and $q:Y\to\mathbf A^1_k$ exhibit $Y$ as the product over $k$.
Fix a prime $\ell$, a bounded constructible complex $A$ on $Y$, a point
$y$ of $Y$ with finite residue field, and a finite set of points $F$ of
$X$. The points of $F$ may be nonclosed.

`WeightAmplification.exists_goodPuncture` finds one closed point $d$ of
$\mathbf A^1_k$ with $|\kappa(d)|>2$ and $d\ne q(y)$ satisfying the
following condition for every $x\in F$. There is a smooth $k$-scheme
$S$ with a locally closed immersion $i:S\to X$ through $x$. Writing
$g:D=Y\times_X S\to Y$ for the projection, there is an open $W\subseteq D$
containing the full preimage of $d$ under $qg$ on which $g^*A$ has lisse
cohomology. Both $S$ and $D$ are separated of finite type over $k$.
The immersion and the open may depend on $x$.

The proof first fixes $x$. In `smoothThrough`, the reduced closure of
$x$ is irreducible and its generic point maps to $x$. Applying
`genericLissity` to the zero complex gives a nonempty smooth open $S$
in this closure, still containing its generic point.

In `good_off_finite` we realize the pullback along $S\to X$ as
$D=\mathbf A^1_S$ using the product squares. This scheme is smooth over
$k$ and hence reduced. Applying `genericLissity` to $g^*A$ gives a
nonempty open $W$ with lisse cohomology. By `Puncture.finite_bad`, the
points outside $W$ over the generic point of $S$ have only finitely many
coordinates in $\mathbf A^1_k$. For any closed $d$ outside that finite
set, `Puncture.shrink` gives an open neighborhood of the generic point
over which every point with coordinate $d$ lies in $W$.

`goodAt_of_shrink` restricts the pullback square and $W$ to this
neighborhood. The lisse condition pulls back by `lisse_preimage`, using
compatibility of ordinary cohomology with pullback and preservation of
local freeness. Finally `Puncture.avoid` excludes $q(y)$ and the union
of the finite exceptional sets for all $x\in F$ at once.
