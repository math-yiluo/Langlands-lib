# The upper middle bound on external products

`WeightAmplification.externalUpper` proves the upper half of
heart preservation on the external square. The factors can be any two
objects satisfying the nonpositive middle bound. The base is a perfect
field of positive characteristic different from the coefficient prime.
The proof derives the result from the stalk definition of the middle
bound and the ordinary cohomology bound for a derived tensor product.

For a point $x$ in the first factor, take the reduced scheme on the
closure of $x$. `genericLissity` supplies a nonempty smooth open $S$ of
this scheme where the restriction of the first object has lisse
cohomology. This open contains the point above $x$, which is generic.
Both the closed and open restrictions preserve the upper middle bound
by `le_pull`. Thus `lisseSupportBound` makes the ordinary upper bound
$-d$ on $S$, where $d$ is its smooth dimension. This is `smoothPiece`.

At a point $z$ of the square, apply this construction to its two
projections, obtaining $S$ and $T$ of dimensions $d$ and $e$. The
range formula `Scheme.Pullback.range_map` lifts $z$ to $S\times_k T$.
The two pullbacks there have ordinary upper bounds $-d$ and $-e$ by
composition of pullbacks and `isLE_pull`. Monoidality of derived
pullback and `DerivedCategory.isLE_tensor` give the ordinary upper bound
$-d-e$ for the restricted external product. The product is smooth of
dimension $e+d$, so `le_of_ordinary` gives the nonpositive middle bound
on it. Finally `leAtImage` uses detection of stalk vanishing under
pullback and the dimension inequality for point closures under a
morphism locally of finite type to recover the bound at $z$.

The same construction gives `le_pull_smooth` for any upper middle
bound $n$ on the base. Pull the piece $S$ back along a smooth map of
relative dimension $e$. The resulting scheme has dimension at most
$e+d$, and `isLE_pull` preserves the ordinary bound $n-d$ there.
Since $(n+e)-(e+d)=n-d$, the upper middle bound is $n+e$.
As for the external product, `leAtImage` transfers this estimate
to the original point. Taking $e=n=0$ gives `le_pull_etale`.
