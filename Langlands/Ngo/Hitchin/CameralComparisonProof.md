# Comparing auxiliary covers and cameral normalizations

`Langlands.Ngo.Hitchin.cameralComparison` proves
`Langlands.Ngo.Hitchin.CameralComparisonStatement`. This is the comparison
on test objects and their morphisms in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §5.2, Lemma 5.2.2, pp. 92–93.
The statement concerns the two descriptions of the normalization problem.
Representability is outside its scope.

Write $D=S\times X$ and $x:D\to S$. Given a characteristic $a:D\to C$
over $X$, write $Y=T\times_C D$, with projections $l:Y\to T$ and
$q:Y\to D$. The map $q$ is finite, flat and surjective by base change.
The curve family $x$ is smooth of relative dimension one, projective and
geometrically integral. Indeed, smoothness and geometric connectedness
give geometric integrality of the original curve, and these properties
pass to the family by base change.

On $U=a^{-1}(C^{rs})$, the map $q$ is étale and the cameral action
makes it a torsor. The proof of `cameral_torsor` projects two test
points to $T$. Their images have the same characteristic, so simple
transitivity gives a unique element carrying one image to the other.
The equivalence of points for the base changed group and injectivity of
projection on points over $D$ give the assertion on $Y$. The same
injectivity shows that a map $\xi:Z\to Y$ over $D$ is equivariant
exactly when $\gamma=l\xi$ is equivariant (`equivariant_iff`).

## From a simultaneous normalization to an auxiliary cover

Suppose $(a,\xi)$ is a normalizing factorization and put $p=q\xi$.
Generic regularity says that $U$ meets every fibre of $x$. Each such
fibre is integral, so the intersection is dense. The source $Z$ is
already smooth and proper over $S$. The main step in `forward` is to
prove that $p$ is finite flat.

`finite_flat_projection` works over affine opens of $S$. This permits
composition of projective morphisms over a quasi-compact, quasi-separated
base. Restricting the normalization preserves its defining properties,
including density on every fibre, since the maps of corresponding fibres
are isomorphisms. The restricted $Y$ is projective and flat over the
affine open. `cover_fibers` proves that its fibres are reduced curves.
On a residue-field fibre the dense open in the smooth integral curve is
schematically dense. Its inverse image under the flat map $q_s$ is
schematically dense and reduced by étaleness. This gives reducedness of
$Y_s$. The dimension of $Y_s$ is at most that of $D_s$ because the
finite morphism $q_s$ is integral. Since $q_s$ is surjective and flat,
one can lift chains of generalizations, giving the reverse bound.
Thus the dimension is one.

Now `simultaneousNormalizationFibers` gives finiteness of $\xi$ and
birationality of $\xi_s$ on each residue-field fibre. Hence $p$ is finite.
To see flatness, `flat_projection` applies `fiberwiseFlatness`, using
smoothness of $Z$ over $S$. On a fibre, $\xi_s$ carries generic points
to generic points by birationality, and $q_s$ does so by flatness.
Consequently every component of $Z_s$ maps dominantly to the integral
curve $D_s$. In `flat_to_curve`, choose a generic point specializing to
the point in question. The stalk map for $p_s$ is injective because the
map from the curve stalk to its function field is injective and the
function field maps injectively to the stalk at the chosen generic
point. Smoothness over the residue field gives normality of $Z_s$, so
its local rings are domains. They are therefore torsion-free, hence
flat, over the valuation rings of the smooth curve. Finiteness and
flatness of $p$ then glue on $D$.

Let $V\subset Y$ be the open supplied by simultaneous normalization.
The open
$$
O=U\setminus q(Y\setminus V)
$$
still meets every fibre of $x$ (`shrink`). Indeed $q$ is closed, and
every point over the generic point of $D_s$ is generic in $Y_s$ since
$q_s$ has discrete fibres. The dense open $V_s$ contains all these
points. Over $O$, the isomorphism on $V$ transfers the cameral torsor
condition to $Z$. Finally $\pi\gamma=ap$, so the regular locus on $Z$
is $p^{-1}(U)$. Its density on each fibre follows from flatness of $p$
by considering generic points (`dense_preimage`).

## Recovering the characteristic and the normalization

Start with an auxiliary object $p:Z\to D$ with toral map $\gamma$.
Its torsor open meets every fibre of $x$ and is therefore fibrewise
dense. Equivariance of $\gamma$ and invariance of $\pi$ make the map
to $D\times_X C$ given by $p$ and $\pi\gamma$ invariant. This target is
separated over $D$. In `descend`, `SchemeAction.genericTorsorDescent`
gives surjectivity of $p$ and a section whose projection to $C$ is a
characteristic $a$ with $ap=\pi\gamma$. This descent applies also over
nonreduced test schemes.

Each $Z_s$ is nonempty by surjectivity. The regular locus is dense in
$Z_s$ by hypothesis, so some point projects to $U$ in $D_s$. Thus $a$
is generically regular on every fibre. The pullback square gives
$\xi=(\gamma,p):Z\to Y$, which is equivariant. Intersect the auxiliary
torsor open with $U$ to obtain a common fibrewise dense open $H$.

Over $H$, `iso_of_torsors` proves that $\xi$ is an isomorphism. Once
a test point of $Z$ is given, any test point of $Y$ lifts uniquely.
Act on the chosen point by the unique group element taking its image
to the desired point. Simple transitivity in the source and target
proves uniqueness. Pulling back along
$Z\times_D q^{-1}(H)\to q^{-1}(H)$ provides the chosen point, and
the unique lifting property identifies the pulled back map with an
identity. This base change is finite, flat and surjective, so the
isomorphism descends.

`normalization_of_torsors` deduces finiteness of $\xi$ from finiteness
of $p$ and $q$, hence properness. Flatness of both projections to $D$
puts the generic points of both schemes over $H$, giving birationality
from the isomorphism there. The open $q^{-1}(H)$ is dense on every
fibre by flatness. Together with smoothness and properness of $Z$ over
$S$, this proves simultaneous normalization. Since the faithfully flat
$p$ is an epimorphism, $ap=\pi\gamma$ determines $a$, and the two
projections determine $\xi$.

## Compatibility with morphisms

Let $b:D'\to D$ come from $S'\to S$ and let $v:Z'\to Z$ satisfy
$\gamma v=\gamma'$ and $pv=bp'$. The forward construction and descent
give faithful flatness of $p'$. In `naturality`, cancellation of $p'$
in $a'p'=\pi\gamma'=abp'$ gives $a'=ab$. The pullback defining $Y$
then gives the unique map $r:Y'\to Y$ with projections $l'$ and $bq'$.
The defining squares for $Y'$ and $Y$ imply that the square over $b$
is cartesian by pullback cancellation. Comparing both projections gives
$r\xi'=\xi v$.
