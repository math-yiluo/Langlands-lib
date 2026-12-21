# Marked modifications through a common model

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
and its proof on pp. 72–73, uses the coinvariant description of components.
The passage through a torus model is motivated by Ngô, *Fibration de
Hitchin et endoscopie*, Lemma 6.6, pp. 30–32. The comparison on refined
squares below is a derived criterion for identifying the projection in
that computation with the class of a marked modification.

Write $J_a$ for the centralizer in the chosen chart and $K$ for a power
of the restriction of scalars of the multiplicative group from a cover.
Consider maps $j:J_a\to B'$ and $q:K\to B'$ over the curve. The definition
`HasMarkedComparison` asks for a refinement of each framed modification
and a single parameter $v$ of a point upstairs. For **every** cocharacter
$n$, the image under $q$ of the column of $v$ with exponents $n$ must equal
the image under $j$ of the cocharacter transition on the refined overlap.

`hasMarkedComparison_of_normalization` proves this criterion from
`UnitRestriction.IsNormComparison` for an open part of the normalization
containing the split mark, with compatible injective deck action and the
stated splitting, transitivity, smoothness, separation, étaleness and
Noetherian hypotheses. Lift the framed square after refinement. The open
sheet through the marked point provides a parameter extended by one,
and all the other deck translates miss the identity sheet. The column
formula therefore applies simultaneously for all $n$.

For smooth affine groups over the curve, a finite flat finitely presented
cover with smooth integral proper source of dimension one over an
algebraically closed field gives the modification degree used in
`HasMarkedComparison.map_class`. Glue the common transition to a $B'$-torsor.
Its component equals the image of the original component by extension of
structure group. Computing the same class by the lifted point gives the
image under $q$ of the inverse lattice degree at $n$. The degree convention
assigns $1$ to the ideal line of a reduced point.

`HasMarkedComparison.computes` transports this calculation along a bijection
induced by $j$ on components. `HasMarkedComparison.of_rightExact` obtains
the required degree formula when the map induced by $q$ is surjective with
kernel the image of the simultaneous deck and lattice differences.
`SplitComponent.computes_of_comparison` uses the component through the
split mark and inverse deck pullbacks for these differences. Under the
hypotheses above and regularity of the mark it identifies **each** marked
class with the projection of its cocharacter to coinvariants. The common
model, its maps, right exactness and the bijection induced by $j$ are inputs.
