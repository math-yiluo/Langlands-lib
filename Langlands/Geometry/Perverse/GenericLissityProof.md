# Finding one open for all the cohomology sheaves

`genericLissity` proves [simultaneous generic lissity](GenericLissity.md).
For a nonempty reduced scheme $X$ of finite type over a perfect field and a
bounded constructible complex $K$, it finds one smooth irreducible affine
open on which every ordinary cohomology sheaf is locally free. If $X$ is
reducible, the open need only meet one component.

## Shrinking for a single module

The argument of `shrinkModule` follows the stratification step in
`WeilConjectures.TraceFormula.ConstructibleGeneration`. For a constructible
module $M$, choose a stratification on which $M$ is locally finitely
presented on each stratum. The union of the interiors of the strata is
dense. Thus any prescribed nonempty open $U$ has a nonempty intersection
$V$ with the interior of some stratum.

The inclusion of $V$ factors through the stratum immersion by
`exists_comp_eq_of_isImmersion_of_isReduced`, since $V$ is reduced and
its image lies in the stratum. Transport the presentation to the condensed
coefficient ring on the stratum by `isLocallyFinitelyPresented_mapMod_iff`
and pull it back along this factorization. Functoriality of pullback gives
local finite presentation of $M|_V$ and keeps it valid on every smaller
open (`presentedOn_mono`).

## A common open for the complex

`shrinkInterval` iterates this step by induction on a finite set of degrees.
At each step the new open remains nonempty and retains the presentations
already obtained. In `exists_affine_lisse`, boundedness supplies a finite
interval $[a,b]$ outside which $H^q(K)$ is zero, hence locally finitely
presented. Apply the induction to the degrees in this interval and take an
affine open neighbourhood of a point in the resulting open.

For its inclusion $j$, `leftDerivedUpperStarHomologyIso` gives
$j^*H^q(K) \simeq H^q(Lj^*K)$ for every $q$. The open inherits a noetherian
topological space from $X$. For the condensed $\overline{\mathbb Q}_\ell$
coefficients, `isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace`
therefore gives local freeness of each $H^q(Lj^*K)$ on the pro-étale site.
This argument requires no Weil action.

## Smoothness and dimension

Finite type over a field makes $X$ noetherian. Since $X$ is reduced and the
field is perfect, the smooth locus is dense. Following the geometric step in
`WeilConjectures.WeilSheaf.SmoothLisseOpen`, `genericLissity` chooses a
nonempty irreducible open inside that locus **before** applying
`exists_affine_lisse`. The resulting nonempty affine open is still
irreducible and smooth. Its inclusion in $X$ is quasi-compact by
noetherianity, so it is of finite type over the field. Its topological
Krull dimension is thus finite and, by nonemptiness, nonnegative. The lemma
`relativeDim` writes this dimension as a natural number $d$ and uses
`smoothOfRelativeDimension_iff_topologicalKrullDim_eq` to obtain smoothness
of relative dimension $d$.
