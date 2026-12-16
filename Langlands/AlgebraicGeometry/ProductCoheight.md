# Codimension at a point of a flat family or a product

`Langlands.AlgebraicGeometry.ProductCoheightStatement` states two
inequalities for the coheight of scheme points. Coheight counts strict
steps of generalization, taking the supremum in the extended natural
numbers.

For a flat morphism $p:X\to Y$, let $x_y$ denote $x$ viewed as a point
of the scheme fibre over $y=p(x)$. The first inequality is

$$
\operatorname{coht}(y)+\operatorname{coht}(x_y)\leq \operatorname{coht}(x).
$$

One can first move along a chain of generalizations in the fibre.
The fibre inclusion embeds the underlying space, so each step remains
strict in $X$. From the last point, flatness permits lifting a chain of
generalizations starting at $y$. This argument uses finite chains even
when a coheight is infinite.

For any pullback $P=X\times_{\operatorname{Spec}K}Y$ over a field, with
projections $f,g$, the second inequality is

$$
\operatorname{coht}(f(z))+\operatorname{coht}(g(z))\leq\operatorname{coht}(z).
$$

Indeed $f$ is flat, and its fibre over $f(z)$ is the base change of $Y$
to the residue field of $f(z)$. The map from that fibre to $Y$ is again
flat. Applying the first inequality at both steps accounts for the two
terms. Equality need not hold, since a point of the product can carry
relations between the coordinates of the two factors.

These statements isolate the product estimate used to sum local jet
conditions in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 5.7.2, printed pp. 103–104, source
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
They apply to arbitrary scheme points, including images of geometric
points over extension fields. They require neither finite type nor
closedness of the points. This module states the inequalities without
proofs.
