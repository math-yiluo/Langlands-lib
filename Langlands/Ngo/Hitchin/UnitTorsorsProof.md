# Restriction of multiplicative torsors along a finite locally free map

`Langlands.Ngo.Hitchin.unitTorsorStatement` proves `UnitTorsorStatement`.
Let $p:X\to Y$ be finite, flat and locally of finite presentation. Fix a
smooth affine commutative group scheme $J$ over $Y$ and an identification
`E : UnitRestriction p J` of its points with units on pulled back tests.
The proof constructs an equivalence $F$ from the groupoid of fppf
$\mathbb G_m$-torsors on $X$ to the groupoid of fppf $J$-torsors on $Y$.
For every $Y$-scheme $T$ it supplies a bijection
$$
  F(P)(T) \simeq P(T\times_Y X)
$$
natural in both $P$ and $T$ and equivariant for `E.gmPoints T`.

This is the torsor comparison used in the description of the spectral
Picard groupoid. Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de
Lie*, §4.4.1, p. 59 and §5.1, p. 90 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
identifies the symmetry groupoid in the linear case with invertible sheaves
on the reduced spectral curve. The proof here derives the general comparison
from Weil restriction and extension of structure group. The construction of
$J$ and the comparison between invertible sheaves and frame torsors are
separate from this result.

## Representing the restricted points

The torsor $P$ is affine over $X$ by `FppfTorsor.affine`. Smoothness follows
from `IntegralTorsorPoint.smooth_of_isIso_leftSMul` by descent along $P$,
where the torsor is trivial. The presheaf $T\mapsto P(T\times_Y X)$
is an fppf sheaf by the sheaf construction `weilRestriction`.

On an affine chart $\operatorname{Spec} A\to Y$, the pullback of $X$ is
$\operatorname{Spec} B$ for a finite projective $A$-algebra $B$. Indeed
finiteness and finite presentation as an algebra give finite presentation
as a module, so flatness gives projectivity. Write $V$ for the pullback of
$P$ to $\operatorname{Spec} B$. The affine Weil restriction of $V$ is smooth
by `affineWeilRestriction_smooth`. Its representing isomorphism on all
tests comes from `affineWeilRestrictionPresheafIso` and the base change
isomorphisms for represented presheaves and for Weil restriction.

The proof of `surjective_affine` adapts the geometric fibre argument of
`AffineChartWeilRestrictionSurjective` to smooth affine surjections. Choose
an algebraically closed field $K$ over a given point of $\operatorname{Spec} A$.
The ring $D=B\otimes_A K$ is Artinian and the residue fields of its reduction
are algebraically closed since they are integral over $K$. Surjectivity and
local finite type of $V$ give a point over each such field. The lemma
`nonempty_algHom_of_isArtinianRing` combines these maps from the coordinate
ring of $V$ into a map to the reduction and lifts it through the nilradical
by formal smoothness. The resulting $D$-point yields a $K$-point of the
Weil restriction above the chosen point. This argument allows nonreduced
fibres and needs no surjectivity hypothesis on $p$.

`SmoothAffineModel.zariskiGlue` glues the local models. The left action on
the restricted presheaf comes from the action on $P$ via `E.gmPoints`.
The latter is a natural multiplicative equivalence, so there is a unique
translation between any two points on a test. The represented action makes
the glued model a $J$-torsor. The representing bijections give `pts_natural`
and `pts_smul`. For $f:P\to Q$, postcompose the universal point of $P$
with $f$ and use the inverse representing bijection for $Q$. By naturality
this acts on every test by postcomposition (`pts_onHom`), proving
equivariance and the functor laws.

## Recovering torsors and arrows

Write $p^*T=T\times_Y X$. The image of the identity under `E.gmPoints J.X`
defines an evaluation map $e:p^*J\to\mathbb G_m$. On an $X$-test $W$, a
point of $p^*J$ corresponds to a point of $J$ on $W$ viewed over $Y$.
Apply `E.gmPoints` there and restrict along the canonical section
$W\to W\times_Y X$ of the first projection. The unit of the adjunction
`Over.mapPullbackAdj` gives this section and `factor` proves the formula.
It shows that $e$ is multiplicative. The same formula for the universal
point $u_P:p^*F(P)\to P$ shows that it is equivariant along $e$.

* **Faithfulness.** Arrows with equal restrictions agree on $u_P$. On
  $p^*F(P)\times_X P$, the second projection is a translate of $u_P$
  evaluated on the first projection. Equivariance gives equality after
  composing with the second projection, which is an effective epimorphism.
* **Fullness.** Pull back an arrow $F(P)\to F(Q)$ and use `Along.compare`
  for the two maps $u_P,u_Q$ along $e$. It supplies an arrow $P\to Q$
  commuting with the universal points. The representing bijection shows
  that its restriction is the given arrow.
* **Essential surjectivity.** For a $J$-torsor $A$, `Along.exists_extension`
  with `twistedTorsorStatement` extends $p^*A$ along $e$ to a multiplicative
  torsor $P$. This uses affineness of $p^*J$ and $\mathbb G_m$. Transposing
  the extension map gives $A\to F(P)$. Pullback preserves the action, and
  evaluating $p^*g$ by $e$ gives precisely `E.gmPoints T g`. Thus the
  transpose is equivariant and `EquivariantMap.toHom` gives an isomorphism.

The resulting equivalence retains the restriction functor and all three
compatibilities of its representing bijections. The proof uses smoothness
of the multiplicative group and obtains smoothness of the restricted torsors
from the affine models, so it needs no additional use of smoothness of $J$.
