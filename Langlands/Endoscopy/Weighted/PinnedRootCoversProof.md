# The two pinned covers at a common parameter: proof

`Langlands.Endoscopy.Weighted.pinnedRootCovers` proves
`Langlands.Endoscopy.Weighted.PinnedRootCoversStatement` for every nonarchimedean local
field $k$ of characteristic zero, finite group $\Gamma$, based data $D,K,B$ and
finite-dimensional real inner product space $E$.

The statement belongs to the comparison of the two covers in J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.3, pp. 163–170 through (20)
(`waldspurger-2009-twisted-weighted-fl`). In the Library it is a comparison of
coordinates. The proof uses only the definitions of `UnramifiedPinning`,
`UnramifiedPinning.IsCover`, `basedAutomorphisms`, `DiagramAmbient` and `CoverAt`,
together with the surjectivity of the projection $\pi$ of the absolute Galois group
$\operatorname{Gal}(k^{\mathrm{sep}}/k)$ onto $\Gamma$ (the field `surj` of
`UnramifiedQuotient`). No other property of $k$ is used.

## Unramified pinnings

The lemmas below are in the namespace `PinnedRootCoversProof`. They are the assertions
of `UnramifiedCoverStatement` on the stability of the bases and on the coroots and
equivariance of a cover, proved here directly from the definitions.

* `image_simple`. Let $\rho:\Gamma\to$ `basedAutomorphisms M.datum M.base` be a star
  action and $\gamma\in\Gamma$. Then the index bijection of $\rho(\gamma)$ maps the set
  `M.simple` of simple indices onto itself. Membership in `basedAutomorphisms` states
  that $i$ lies in the support of the base if and only if its image does. This gives
  the inclusion of the image. Every simple $i$ is the image of the preimage of $i$,
  which is simple by the same equivalence.
* `isCover_coroot`. If `a.IsCover m f e j` holds, then $e$ sends the coroot of index $i$
  to the coroot of index $j(i)$. Case analysis on the two pinnings turns `IsCover` into
  `IsDiagramLieCover`, and its field `coroots` is this statement.
* `isCover_star`. Under the same hypothesis,
  $e\circ\alpha(\gamma)_*^{-1}=\mu(\gamma)_*^{-1}\circ e$ on cocharacters, where
  $\alpha,\mu$ are the star actions of $\Gamma$ on the two data and
  $\alpha(\gamma)_*^{-1}$ denotes `(α γ).val.coweightEquiv.symm`. After case analysis
  each star action $\rho$ satisfies $\rho\circ\pi=$ `pinningStar` of its pinning. Choose
  $\sigma$ with $\pi(\sigma)=\gamma$. The two actions at $\gamma$ become the star actions
  of $\sigma$ on the two pinnings. The field `star` of `IsDiagramLieCover` at $\sigma$
  then gives the identity.

## The compatibilities

`compatible` proves `CoverAt.Compatible` for every `Q : p.CoverAt x`.

* Projection. For $y$ in the cocharacters of $B$, the field `lift` of `DiagramAmbient`
  gives $T.f(y)=C.g(C.e(y))$. The fields `ambient` and `sc` of `CoverAt` identify
  $C.g$ with $i$ and $C.e$ with $j$, so $T.f=i\circ j$.
* Coroots and equivariance. `isCover_coroot` and `isCover_star` apply to the field
  `firstCover`, with $e=T.e_1$, index bijection `C.firstIndex` and target pinning
  `p.left x`. The datum and action of `p.left x` are those of the epsilon Levi
  `(F.left x).G`. For the field `secondCover` the map is $e=C.h^{-1}\circ T.e_2$, the
  index bijection is `C.secondIndex` and the target pinning is `p.right x`, whose datum
  and action are those of `F.right x`. This gives `coroot₁`, `coroot₂`, `star₁` and
  `star₂`.
* Bases. `image_simple`, applied to the star actions `Q.first` and `Q.second`, gives
  `based₁` and `based₂`.
* Transport. For $\gamma\in\Gamma$ choose $\sigma$ with $\pi(\sigma)=\gamma$. The field
  `transport` of `CoverAt` at $\sigma$ is the required transport at $\gamma$.

## The diagram on the pinned groups

A `DiagramLieData` on the pinned groups has torus maps, a root table and an ambient
diagram whose types use the data `pinningDatum` of the pinnings. The corresponding
fields of `CoverAt` have types that use the based data `(F.left x).G.datum`, `Q.A`,
`(F.right x).datum`, `Q.Z` and `K`. These agree with the data of the pinned groups only
through the indices of the family `UnramifiedPinning`.

`lieDiagram_of_pinnings` is therefore stated for five arbitrary based data with star
actions and unramified pinnings $m,a,h,b,g$. Its other hypotheses are arbitrary torus
maps $T$, a root table $P$, an ambient diagram $C$, morphisms $f_1:a\to m$ and
$f_2:b\to h$ of pinned groups with the two `IsCover` predicates, semisimplicity of the
two cover data, and transport for every $\sigma$ with the star actions evaluated at
$\pi(\sigma)$. Case analysis on the five pinnings replaces each based datum by the datum
of its pinned group. It also replaces each star action $\rho$ by one with
$\rho\circ\pi=$ `pinningStar`. After `UnramifiedPinning.pinned` is unfolded, the given
$T$, $P$, $C$, $f_1$, $f_2$, the two cover predicates and the semisimplicity hypotheses
have exactly the types of the corresponding fields of `DiagramLieData`. The transport
field at $\sigma$ is the given transport at $\sigma$, rewritten with the five equalities
$\rho(\pi(\sigma))=$ `pinningStar` $(\sigma)$. The resulting diagram has the given
$D$, $E$, $T$, $P$, $C$ and morphisms. The data and maps are equal by `rfl`, and $T$,
$P$, $C$ are heterogeneously equal by `HEq.rfl`.

`lieDiagram` applies this lemma to `p.left x`, `Q.a`, `p.right x`, `Q.b` and `p.G`,
with the torus maps, table, ambient diagram, morphisms, covers, semisimplicity and
transport of `Q`. Its conclusion is `CoverAt.LieDiagram`.

`pinnedRootCovers` combines `compatible` and `lieDiagram`.
