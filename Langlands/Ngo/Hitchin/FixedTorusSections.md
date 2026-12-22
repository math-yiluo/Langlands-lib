# Sections of the normalized fixed torus

This module computes the global sections of the normalized fixed torus $J^\flat$ over the
curve families of test schemes. Over a geometric curve with a finite unramified fixed torus,
it concludes that these sections are the points of a finite étale group scheme over the
field. The source is Ngô, *Le lemme fondamental pour les algèbres de Lie* (Publ. Math. IHÉS
111, 2010). It uses Corollary 4.8.1 (p. 68), the description of $J^\flat_a$ in part 2 of the
proof of Proposition 4.8.2 (pp. 68–69), and the Galois description of $J^\flat_a$ stated
just before Lemma 4.8.4, together with that lemma (p. 69).

## Setting

`ComponentFixedNorm` models $J^\flat$ through a connected component $Z$ of the normalized
split cameral cover, the one selected by the mark, and its stabilizer $G$. Let $p : Z \to Y$
be the projection to the curve. Let $J$ be the restriction of $\mathbb{G}_m$ along $p$
(`UnitRestriction p J`). Let $K = J^I$ be a power of $J$ indexed by a basis $b$ of the
cocharacter lattice $N$ (`PowerCoordinates J K I`). An element $g$ acts on $K$ by pulling back
along the inverse deck transformation, combined with the integral matrix of
$\rho(g)$ in the basis $b$ (`UnitRestriction.inducedAction`, which is
`SplitComponent.fixedAction` in the cameral setting). The fixed group of this action is
`Q.fixedGroup (E.inducedAction σ U b ρ)`. This is the group
$\bigl(\prod_{Z/Y}(T\times_Y Z)\bigr)^{G}$ of Ngô's Galois description, with
$T = N\otimes\mathbb{G}_m$ written in the coordinates given by $b$.

`fixedTorus k b ρ` is the corresponding torus fixed group over the field. It is the fixed
group of $G$ acting on $\mathbb{G}_m^I$ over $\operatorname{Spec} k$ through the same
matrices, with the trivial action on $\mathbb{G}_m$. It is built from
`PowerCoordinates.power` and `PowerCoordinates.canonical`. Under the coordinates of $b$, it is
the fixed torus $T^{G}$ of Ngô's Lemma 4.8.4, where $G$ plays the role of the stabilizer
$W_{\tilde a}$ of the component.

## Points of a fixed group of a matrix action

These results hold over any base scheme.

- `PowerCoordinates.postcomp f W` is composition with a homomorphism $f$, as a homomorphism of
  the groups of $W$-points. `PowerCoordinates.pointsEquiv` identifies the points of a power
  with the families of their coordinates, using the projections. The inverse uses the
  inclusions of the factors.
- `matrix_proj` computes the coordinates of `D.matrix b L e` as
  $\sum_i m_{ij}\,(\mathrm{proj}_i \circ e)$, where $m_{ij}$ is the $j$-th coordinate of
  $L(b_i)$. This comes from `column_proj`. `pointsEquiv_matrix` is the same formula on points:
  the $j$-th coordinate of the image of $x$ is $\prod_i (x_i\circ e)^{m_{ij}}$.
- `matrixFixedTuples b ρ ε` is the subgroup of tuples $y\in A^I$ with
  $\prod_i \varepsilon_g(y_i)^{m_{ij}(g)} = y_j$ for all $g$ and $j$. Here
  $\varepsilon_g$ are endomorphisms of a commutative group $A$. `matrixFixedTuplesCongr` carries
  these subgroups along a group isomorphism that intertwines the endomorphisms.
- `PowerCoordinates.fixedPointsEquiv` identifies the $T$-points of
  `C.fixedGroup (D.matrixAction b ρ e)` with `matrixFixedTuples b ρ (postcomp (e g).asHom T)`.
  The map is composition with the inclusion of the fixed group followed by the coordinates.
  It is injective because the inclusion is a kernel (`kernelPointsEquiv`). It is surjective
  by `fixed_points` and `pointsEquiv_matrix`. `fixedPointsEquiv_apply` and
  `fixedPointsEquiv_comp` record its value and its naturality in the test scheme.

## Restricted units over curve families

Let $k$ be separably closed and $Y$ a scheme over $\operatorname{Spec} k$. Let $p: Z \to Y$
be such that $Z$ is integral and $Z \to \operatorname{Spec} k$ is proper and smooth.

- `UnitRestriction.coverTestProj p T` is the projection from the cover
  $Z\times_Y(T\times_k Y)$ of the curve family of a test scheme $T$ to $T$.
  `coverTestProj_naturality` records its naturality.
- `coverTestProj_bijective`: pullback of global functions along this projection is bijective.
  `pullbackLeftPullbackSndIso` identifies the cover with $T\times_k Z$. The theorem
  `Scheme.bijective_appTop_pullback_fst_of_proper_flat` of the `weil-conjectures` package
  (Stacks, Tag 0E0L) then applies to $Z\to\operatorname{Spec} k$. Its fibres are
  geometrically reduced because the morphism is smooth (`Smooth.geometricallyReduced`). They
  are geometrically connected because $Z$ is integral, hence connected, and $k$ is
  separably closed (`GeometricallyConnected.of_connectedSpace_of_isSepClosed`).
- `UnitRestriction.curvePoints E T` identifies the sections of $J$ over the curve family of
  $T$ with the units of $T$, that is with the $T$-points of $\mathbb{G}_m$. It composes the
  defining identification `E.points` with the inverse of this ring isomorphism and with
  `Gm.pointsEquiv`. `curvePoints_val` and `curvePoints_natural` give its value and its
  naturality in $T$.
- `deckMap_family`: a deck transformation $i$ of $Z$ over $Y$ acts trivially on these
  sections. By `deckMap_points` it acts through the translation `deckTest` of the cover of the
  family. That translation commutes with the projection to $T$ (`deckTest_fst`), and the
  global functions of the cover all come from $T$. `deckAction_family` and
  `curvePoints_deck` give the same statement for the deck action of $G$.

## Sections of the fixed group

`UnitRestriction.fixedSectionsEquiv E σ U b Q ρ T` is a group isomorphism

$$(\mathrm{family}\ Y\ T \to J^\flat) \;\cong\; (T \to \texttt{fixedTorus}\ k\ b\ \rho),
\qquad J^\flat = \texttt{Q.fixedGroup (E.inducedAction σ U b ρ)}.$$

It is the composite of `fixedPointsEquiv` for $J^\flat$ and the transport of fixed tuples along
`curvePoints`. The transport is allowed because the deck action is trivial on these sections
(`curvePoints_deck`). The last step is the inverse of `fixedPointsEquiv` for the fixed torus.
This is the global form of Corollary 4.8.1: on a proper connected cover, the sections of the
Weil restriction of $T$ are the constant points of $T$, so the $G$-fixed sections are the
points of $T^{G}$. `fixedSectionsEquiv_coord` gives the coordinates of the image.
`fixedSectionsEquiv_natural` proves naturality: pulling a section back along
$f: T'\to T$ (by `(Over.pullback Y.hom).map f`) corresponds to composing its image with $f$.

## Finite étale inertia

`UnitRestriction.fixedGroup_finiteEtaleSections` assumes the hypotheses above. It also assumes
that `(fixedTorus k b ρ).X.hom` is finite and formally unramified. A finite morphism is of
finite type, so together these say that the fixed torus is finite and unramified over $k$.
The theorem then states that there exist a commutative group scheme $F$ over
$\operatorname{Spec} k$ and isomorphisms
$e_S : (\mathrm{family}\ Y\ S \to J^\flat) \cong (S\to F)$, natural in $S$, with $F$ finite and
étale over $k$. The witness is $F = $ `fixedTorus k b ρ` with $e =$ `fixedSectionsEquiv`.
Étaleness comes from `Etale.of_formallyUnramified_of_flat`. Every scheme over a field is flat
over it. Finite type over the Noetherian base $\operatorname{Spec} k$ gives finite
presentation.

`SplitComponent.fixedGroup_finiteEtaleSections` specializes this to the setting of
`ComponentFixedNorm`. There $k$ is algebraically closed and
$Y = $ `Over.mk (Hitchin.projection X (Over.mk s))` is the curve over the geometric point
$s$. The cover is the marked component `A.projection.left` with its deck action `A.deck` of
the stabilizer `L.2`, and $\rho$ is the cameral representation restricted to `L.2`. The
hypothesis `ComponentDeck.CurveProperties A.projection.left (Hitchin.projection X (Over.mk s))`
supplies integrality of the component and properness and smoothness (of relative dimension 1)
of the component over $k$. `SplitComponent.curve` provides that hypothesis under the
conditions stated there. The finite unramified hypothesis on `fixedTorus k b ρ` is
Ngô's hypothesis that $T^{W_{\tilde a}}$ is finite and unramified.

The automorphisms of a $J^\flat$-torsor are the global sections of $J^\flat$. So this is the
part of Lemma 4.8.4 that bounds the inertia of the Picard stack $P^\flat_a$: its automorphism
groups are finite étale. This module does not prove the representability of $P^\flat_a$, its
Deligne–Mumford property or the properness of its neutral component.
