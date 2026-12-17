# Generic regularity by evaluation at one point

`Langlands.Ngo.Hitchin.exists_generic_regular_parameter` supplies the
generic regularity needed in the nonemptiness argument of Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), Proposition 4.7.1, pp. 64–66. It also proves smoothness of the
parameter scheme.

Let $X$ be a smooth proper geometrically connected curve over an
algebraically closed field $k$, and take $\deg D>2g(X)$. Assume the
reduced root datum satisfies `GoodCharacteristic` over $k$ and that the
split toral quotient $\mathfrak c$ is smooth over $k$. Suppose the
twisted Chevalley bundle has the positive weighted presentation
`HasSplitPresentation` and its section functor is represented by $B$.
Then $B$ is smooth over $k$ and some generic point of an irreducible
component of $B$ belongs to `genericallyRegular` for the universal
parameter.

Choose a nonempty étale chart of $X$ with a line frame and an outer
frame by `exists_split_chart`. The chart is locally of finite type, so
it has a rational point. Restriction gives both frames at a rational
point $x$ of $X$. By `toralDiscriminant` the split regular open is
nonempty. It too contains a rational point. Transport its value to the
twisted fibre at $x$ by the inverse of `baseCoords`. The formula
`preimage_twistedRegular_coords` ensures that the resulting value is
regular.

The evaluation map from $B$ to this fibre is smooth and surjective by
`pointEvaluation_proof`, using the degree and presentation hypotheses.
A point above the chosen value therefore has regular characteristic at
the mark, so the generically regular open of $B$ is nonempty. The set of
generic points of components is dense in the underlying space of any
scheme, hence meets this open. Finally `baseIso` identifies the fibre
with the base change of $\mathfrak c$ to the mark. Its structure map is
smooth, and composing with evaluation proves smoothness of $B$.
