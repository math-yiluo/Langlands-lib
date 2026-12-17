# Affine twists by discrete étale torsors

`Langlands.Ngo.affineTwist` proves `Langlands.Ngo.AffineTwistStatement` from
`Langlands.Ngo.EtaleTwist`. Let $\rho$ be a right étale torsor on $X$ under a
discrete group $D$, and let $a$ be a left action of $D$ on an affine
morphism $Y\to X$ by $X$-automorphisms. There is an affine morphism $N\to X$
with natural bijections $Y(T)\simeq N(T)$ for each test $T\to X$ equipped
with a frame $e\in\rho(T)$. Here $Y(T)$ denotes morphisms over $X$.

The geometric motivation is the twisting of the pinned group and its spaces
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §1.3.1–3, pp. 10–11. The proof treats the underlying affine
scheme and allows $D$ to be infinite.

## Coordinates on framed tests

For $d\colon T\to D$ locally constant, `act` glues the maps $a(i)\circ x$
on the open fibers $d^{-1}(i)$ of $T$. Distinct fibers have empty intersection.
Restriction to any test on which $d$ becomes constant gives the prescribed
constant action. This characterizes the glued map, proves naturality and,
by restricting twice, gives $(dd')\cdot x=d\cdot(d'\cdot x)$.

For frames $e,e'$ on the same test, `ratio` is the unique locally constant
$r(e,e')$ with $e\,r(e,e')=e'$. Uniqueness gives compatibility with pullback
and $r(e,e')r(e',e'')=r(e,e'')$. A `Point` over $T$ assigns a coordinate
$z(f,s)\in Y(S)$ to **every** $f\colon S\to T$ and $s\in\rho(S)$, even when
$T$ has no frame. Coordinates commute with restriction and satisfy
$$
z(f,s)=r(s,s')\cdot z(f,s').
$$
Given $e\in\rho(T)$, `evaluate` sends $z$ to $z(\mathrm{id}_T,e)$. Its inverse
sends $x\in Y(T)$ to the family $r(s,f^*e)\cdot f^*x$. The ratio identities
prove the two compatibility conditions for this family.

## Sheaf and size

As in `Langlands.Ngo.Hitchin.LineTwistSheaf`, `points_isSheaf` works for
any subcanonical topology on the slice. For a matching family on a covering
sieve of $T$, pull the sieve back along $f\colon S\to T$ and read the family
in the restrictions of $s$. The representable sheaf of $Y$ glues the resulting
maps to one coordinate on $S$. Its separatedness proves the restriction and
frame identities and uniqueness of the amalgamation. This applies in particular
to the fppf topology.

The group universe $v$ is independent of the scheme universe $u$. For every
$f\colon S\to T$ with $\rho(S)$ inhabited, retain just the coordinate in one
chosen frame. The frame identity recovers every other coordinate. This gives
an injection into a type in `Type (u + 1)` in `points_small`. The resulting
shrunk presheaf `twistFunctor` inherits the fppf sheaf condition by natural
isomorphism after lifting universes. Over a framed $T$, `framed` uses evaluation
in the pulled back frame and the slice adjunction to represent the restriction
of this sheaf by $Y\times_X T$ over $T$.

## Descent of the affine model

For an affine test $B\to X$, apply `affine_frame` to the pulled back torsor.
Glue the local frames on the disjoint union of an étale covering family using
the Zariski sheaf condition. On an empty overlap two frames agree because their
ratio is the identity. `Langlands.GroupScheme.Descent.affineEtaleRefinement`
then gives a surjective étale map $C\to B$ with $C$ affine carrying a frame.
Quasi-compactness is used here only on the affine base $B$.

Over $C$ the sheaf is represented by $Y\times_X C$, which is affine since
$Y\to X$ is affine. `FppfQuasiAffineRepresentabilityDescent.quasiAffineModel`
gives a representative over $B$. `LocalRepresentation.localRepresentativeIso`
identifies its pullback with the affine model over $C$, so
`FaithfullyFlatAffineDescent.isAffine_of_isPullback` proves that the
representative over $B$ is affine. On the affine open cover of $X$,
`LocalRepresentation.exists_representation` glues the representatives and
`LocalRepresentation.property_of_local_representations` gives affineness of
the resulting morphism $N\to X$.

Finally `bundle` inverts the composite of representability, decoding and
evaluation in $e$ to obtain the chart $x\mapsto [e,x]$. Naturality follows
from restriction of coordinates. For a constant $d\in D$ the coordinate in
$e$ is $a(d)$ applied to the coordinate in $ed$, giving the required convention
$$
[ed,x]=[e,a(d)\circ x].
$$
