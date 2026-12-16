# The two descriptions of simultaneous cameral normalizations

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), pp. 92–93, §5.2 and Lemma 5.2.2, describes the same
normalization problem by a smooth family mapping equivariantly to the
toral scheme. `Langlands.Ngo.Hitchin.CameralComparisonStatement` gives
the comparison on test objects with compatibility under morphisms.

Let $X$ be a smooth geometrically connected projective curve over a field.
The toral map $\pi:T\to C$ over $X$ is finite, flat and surjective,
with $C$ separated over $X$. A finite étale group scheme $W/X$ acts on
$T$ preserving $\pi$. Over the regular semisimple open $C^{rs}$ the
map is étale and the action is simply transitive in each fibre on all
test schemes.

Fix a test scheme $S$ over the field, a scheme $Z$ over $S\times X$,
an action of the pullback of $W$ on $Z$ over $S\times X$ and a map
$\gamma:Z\to T$ over $X$. Together with the parameter projection, this
last map specifies the map to $S\times T$.

* `IsAuxiliaryCameralCover` is the condition for the auxiliary problem
  $\mathcal B'$. The source is smooth and proper over $S$, finite flat
  over $S\times X$ and a torsor over an open surjecting onto $S$. The
  map $\gamma$ is equivariant and the preimage of $C^{rs}$ under
  $\pi\gamma$ is dense in every fibre of $Z$ over $S$.
* A `CameralFactorization` consists of a characteristic $a:S\times X\to C$
  over $X$ and a map $\xi:Z\to\widetilde X_a$ over $S\times X$.
  `IsNormalizingFactorization` requires that $a$ be generically regular
  semisimple in every fibre, that $\xi$ induce $\gamma$ under the toral
  projection, and that $\xi$ be an equivariant simultaneous normalization
  in the sense of §5.1.1 with the action `cameralAction` on the target.

The assertion says that each such normalization gives an auxiliary
object, and that each auxiliary object gives a unique normalizing pair
$(a,\xi)$. In particular the source and action remain fixed throughout.
For two factorizations over $S'$ and $S$, any map of their sources over
the change of curve family induced by $S'\to S$ that preserves the toral
map forces the first characteristic to be the pullback of the second.
There is then a unique cartesian comparison of the cameral covers
preserving the toral projection and intertwining the normalization maps.
This includes isomorphisms of auxiliary objects and their base changes.

In the inverse construction, one can descend $\pi\gamma$ using
`SchemeAction.GenericTorsorDescentStatement`. The torsor open meets
each fibre of the curve family and is therefore fibrewise dense. The
recovered characteristic gives a map to the cameral cover by the
pullback square. On the common torsor open the equivariant map of
torsors is an isomorphism. In the forward direction one needs the
finiteness and fibre comparison for a simultaneous normalization,
flatness over the smooth curve family and the isomorphism over the
regular semisimple open. This comparison concerns the two moduli
problems and makes no representability assumption on a space of
unmarked covers.
