# Proof of the regularity of local tests

`Langlands.Stabilization.Ordinary.Local.localTestRegularity` proves
`Langlands.Stabilization.Ordinary.Local.LocalTestRegularityStatement`
(module `Langlands.Stabilization.Ordinary.Local.LocalTestRegularity`).
The second conjunct, the Lie group atlas at an infinite place, is the
private lemma `atInfinity`. The first conjunct, continuity of every test,
follows from it at infinite places and from local constancy at finite
places.

## Plot smoothness on the atlas of a smooth affine group

Let $k$ carry an `RCLike` structure, let $G$ be an affine group scheme over
$k$ that is smooth of constant relative dimension $d$, and let
$c\colon k\to\mathbb C$ be an isometric ring homomorphism. The private lemma
`comparePlots` shows that, for the charts
`Langlands.GroupScheme.General.affineBaseChangeChartedSpace` on $G(k)$ with
model $k^d$, a function $f\colon G(k)\to\mathbb C$ is plot smooth with
respect to $c$ (`Langlands.GroupScheme.IsPlotSmooth`) if and only if it is
smooth for these charts.

The map $c$ is additive and continuous, hence real linear; call this real
linear map $L$. It is injective, so it has a real linear left inverse
$r\colon\mathbb C\to k$, which is continuous because $\mathbb C$ is finite
dimensional over $\mathbb R$. By
`Langlands.GroupScheme.General.affineBaseChange_contMDiff_iff_coordinateSmooth`
a family $p\colon M\to G(k)$ is smooth for the charts if and only if every
regular function along $p$ is smooth as a $k$-valued function.

* If $f$ is plot smooth, apply plot smoothness to the identity family of
  $G(k)$. It is smooth for the charts, so its regular functions are smooth
  with values in $k$; composing with $L$ shows that the identity family is
  coordinate smooth with respect to $c$. Hence $f$ is smooth for the charts.
* If $f$ is smooth for the charts and $p$ is coordinate smooth with respect
  to $c$, applying $r$ to the $c$-images of the regular functions along $p$
  recovers the regular functions themselves. So $p$ is smooth for the
  charts and $f\circ p$ is smooth.

## Transport to the rational points of a component

The private lemma `localAtlas` treats a component $C$ over such a field $k$.
Reductivity makes the underlying scheme affine and supplies the relative
dimension `Langlands.GroupScheme.IsConnectedReductive.smoothDimension`. The
model space is $E=k^d$, which is finite dimensional over $\mathbb R$ because
$L$ embeds $k$ in $\mathbb C$. The affine points carry the charts above and,
by `Langlands.GroupScheme.General.affineBaseChangeLieGroup`, are a real Lie
group.

The group isomorphism
`Langlands.GroupScheme.GaloisPointComparison.rationalCoeffEquiv` from the
rational points to the affine points agrees pointwise
(`rationalCoeffEquiv_eq`) with the homeomorphism
`Langlands.GroupScheme.rationalPointsAffineHomeomorph`, so it is a
homeomorphism for the point topology of the component. Pull the charts back
along it (`Langlands.Geometry.Manifold.pullbackChartedSpace`). The private
lemma `pullLie` transfers the Lie group laws: multiplication and inversion
on the rational points correspond under the isomorphism to those on the
affine points, and
`Langlands.Geometry.Manifold.contMDiff_pullback_iff` converts smoothness. Smoothness
of $f$ for the pulled-back charts is smoothness of $f$ composed with the
inverse homeomorphism
(`Langlands.Geometry.Manifold.contMDiff_from_pullback_iff`), which by
`comparePlots` is plot smoothness of that composite.

## The two conjuncts

At an infinite place $w$, `atInfinity` applies `localAtlas` to the
completion with its `RCLike` structure
(`Langlands.Global.InfinitePlaceGroupPoints.completionRCLike`) and the isometric extension
embedding into $\mathbb C$. The condition `LocalTestData.smooth` at $w$ is
the conjunction of plot smoothness of the transported function and
membership in `LocalTestData.biFinite`. The comparison changes only the
first conjunct, so the same charts serve for every subgroup $K$.

For continuity, a test on a component satisfies `LocalTestData.smooth` by
definition of `LocalTestData.componentTests`. At an infinite place this
gives smoothness for the charts of `atInfinity`, hence continuity. At a
finite place it gives local constancy, hence continuity.
