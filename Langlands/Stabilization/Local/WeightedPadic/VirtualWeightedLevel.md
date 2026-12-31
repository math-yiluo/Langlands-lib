# A uniform level on the inducing side

`weighted_level` proves the level assertion of
[`VirtualWeightedStatement`](VirtualWeighted.md) for any linear extension
having the specified generator values. Its proof uses the realization by
normalized induction in `IsWeightedFamily`.

A section vanishing on the compact subgroup of the parabolic chart vanishes
everywhere. By covariance it vanishes on the image of the Iwasawa product
map. If the section took a nonzero value elsewhere, its fiber there would be
nonempty and open by local constancy, so of positive Haar measure. The
Iwasawa pushforward formula gives that fiber measure zero instead.

Let $K$ be the prescribed ambient level. By compactness of the subgroup of
the chart, all its elements $k$ satisfy $k^{-1}i(h)k\in K$ for $h$ in a
single neighborhood of the Levi identity. Shrink this neighborhood so the
root function is constant and the height vanishes, using local constancy of
both functions. Then the normalized inducing factor is one simultaneously
for all imaginary parameters. Van Dantzig's theorem supplies a compact open
Levi subgroup $H$ inside this neighborhood.

On a $K$-fixed vector, right translation by $k^{-1}i(h)k$ and the covariance
law now imply that the section value at $k$ is fixed by $H$. If the inducing
representation has no such nonzero vectors, compact restriction detects
that the section is zero. For any bi-$K$-invariant test function the integrated
action has image in the $K$-fixed vectors. Consequently its composition with
the twisted operator and weight is zero on each generator defining
`withoutFixed`. Span induction proves the required vanishing with the same
$H$ for every such test function.
