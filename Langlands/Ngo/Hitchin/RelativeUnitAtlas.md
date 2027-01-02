# A common relative chart for unit powers and their extensions

`Langlands.Ngo.Hitchin.RelativeUnitAtlasStatement` is a derived presentation
criterion for the Picard stacks used in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.3.5 (p. 59) and §5.5 (p. 98). Ngô uses curve
deformation theory for smoothness and then works with components of the
smooth stack. The criterion supplies scheme charts in a situation where one
can start with line bundles on a finite cover.

Let $X_0$ be a smooth proper curve of relative dimension one over a field $k$,
let $B$ be an affine locally Noetherian $k$-scheme, and let $X$ be given by a
cartesian square identifying it with the base change of $X_0$ to $B$.
Take a finite flat locally finitely presented morphism $p:V\to X$. Let $J$
be a smooth affine commutative group scheme over $X$ representing the units
of $V$ over $X$. Thus `UnitRestriction` identifies $J(T)$ naturally as a group
with the units of the global sections on $T\times_X V$ for each $X$-scheme $T$.
Take a commutative group scheme $K$ over $X$ with `PowerCoordinates` exhibiting
it as the power of $J$ indexed by a finite set `I`. The projections
and inclusions satisfy the biproduct identities.

Let $i:K\to H$ be a smooth homomorphism to a smooth affine commutative group
scheme over $X$. Assume that for every algebraically closed field $\Omega$ in
the scheme universe, every $c:\operatorname{Spec}\Omega\to B$, and every
$H$-torsor on $X_c$, there is a $K$-torsor on $X_c$ mapping to it equivariantly
along $i$. No surjectivity condition on the scheme map $i$ is imposed.

Then there is a scheme $U$ locally of finite presentation over $B$ and a
pair of torsors $P,Q$ on $X_U$ under $K,H$ respectively, with an equivariant
map from $P$ to $Q$ along $i$. Both give smooth surjective presentations of
their respective bundle stacks over $B$. In each case, for every test scheme
over $B$ and bundle on its curve, the presheaf of maps to $U$ together with
an isomorphism from the pulled back chart bundle to the test bundle is
represented by a scheme smooth and surjective over the test.

The criterion leaves the choice of a cover, a smooth homomorphism, and the
existence of geometric reductions for any particular centralizer to the application.
It makes no assertion that $U$ is smooth over $B$.
