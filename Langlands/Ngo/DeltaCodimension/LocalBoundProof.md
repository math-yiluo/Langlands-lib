# Coheight of a jet of positive split defect

`Langlands.Ngo.DeltaCodimension.localBound` proves `LocalBoundStatement`
from `SplitDefect`. Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.7, Proposition 5.7.1 (p. 103), gives an extra unit of codimension
for a root valuation stratum of positive local defect. The theorem
passes from this stratum bound at a uniform jet level to a bound at
each individual jet in split invariant coordinates.

Choose a `Fintype` structure on the finite root index set. The theorem
`Langlands.Ngo.finite_weylGroup` gives finiteness of the Weyl group.
Apply `uniformStrata` with the bound $B=d$, so the level for all defects
up to $d$ is $N=2(d+\operatorname{rank}_{\mathbb Z}X)+1$. Since $i\le d$,
the geometric detection equivalence applied to `HasSplitDefect` places
the point of the length-$N$ jet of $a$ in a stratum $Z$ of label defect
$i$. Positivity of $i$ gives $i+1\le\operatorname{schemeCodim}(Z)$.

By definition `schemeCodim Z` is the infimum of `Order.coheight` over
all scheme points of $Z$. Evaluating the infimum inequality at the jet
point proves the required bound. This works over the given extension
$K\to\Omega$ even when the image point over $K$ is not closed.
