# A split signed cover on a nonsplit torus

Take a nontrivially normed field $F$ of characteristic zero with proper
metric, so $F$ is locally compact. Conversely a locally compact nontrivially
normed field is proper. The local statements use small fields (`Type`) as in
`EllipticSL2`. Let $E=F(\sqrt d)$ be a quadratic field and $S$ its norm-one
torus in $G=\mathrm{SL}_2$. Use the module topology on $E$, the matrix
topology on the norm-one subgroup `Torus d`, the affine evaluation topology
on scheme points, and the subspace and quotient topologies on the covers.

`PointComparison d` specializes T. Kaletha, *On L-embeddings and double
covers of tori over local fields*, American Journal of Mathematics 148
(2026), Definition 3.1.1 and Remark 3.1.3 (pp. 1236–38), Definition 6.1.2
(pp. 1277–78) and Definition 6.4.1(1) (p. 1283).

* With $M=S$, the identity is a maximal torus inclusion and an fppf
  abelianization. The induced map of tori is the identity. Accordingly the
  pullback `LeviCover` maps isomorphically to `DoubleCover` by forgetting
  the redundant base point. The inverse appends the projection. The sign is
  unchanged. The assertion includes `IsDoubleCover`, in particular the
  exact sequence and covering map.
* `coordinate d` is the existing `affineTorusEquiv` over $F$ and is a
  homeomorphism. At a point with coordinate $z$, the primitive embedding
  character evaluates to $z$. The positive root is twice that character
  and evaluates to $z^2$. The other root evaluates to $z^{-2}$.
* The section is specified even before the signed quotient. The extra
  sign is one and the orbit coordinate is $z$ for a positive representative
  and $z^{-1}$ for a negative one. Indeed the symmetric orbit map sends
  $x$ to $x/\bar x$, and $\bar z=z^{-1}$. Both the signed lift and the
  resulting section of the Levi pullback are continuous group homomorphisms.
* The comparison with `EllipticSL2.rootCover` is an isomorphism of
  topological groups respecting projection, sign and section. The latter
  model uses the positive root and its section sends $z$ to $(z,[z])$,
  with the class taken modulo scalar norms in $E^\times$. `LocalClasses d`
  supplies the index-two norm calculation for the sign convention of
  `EndoscopicSL2.coverInclusion`.

`LocalExample d` joins this calculation to the geometric Levi and
nonsplitting properties. `LocalCoversStatement` includes the real case
$d=-1$, with an isomorphism to the circle, and the fields $\mathbb Q_p$
with $d=p$ for every prime. The valuation of $p$ is odd, including for
$p=2$. In both cases the algebraic torus is nonsplit and does not occur
as the given Levi over $F$, while the central extension of its group of
points has a continuous splitting. This concerns the signed cover attached
to the complementary roots. It makes no splitting claim for extensions
attached to other endoscopic data.
