# The Picard group of the normalized fixed torus

Source: Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §4.8, pp. 68–69: Corollary 4.8.1,
Proposition 4.8.2(2) with its proof, and Lemma 4.8.4.

In §4.8 the global Néron model \(J^\flat_a\) is described as the fixed points
of the Weyl group in the Weil restriction of the torus \(T\) along the
normalized cameral curve (Corollary 4.8.1). Proposition 4.8.2(2) states that
the neutral component of the Picard stack \(\mathcal P^\flat_a\) of
\(J^\flat_a\)-torsors is an abelian stack. Lemma 4.8.4 adds that if, for the
stabilizer \(\widetilde W_a\) of a connected component, the fixed torus
\(T^{\widetilde W_a}\) is finite and unramified, then \(\mathcal P^\flat_a\) is
an abelian Deligne–Mumford stack. This module gives these statements the form
used for unframed Picard groups. It defines the finiteness condition on
sections, states the representability and properness of the Picard group as a
named premise, and applies the premise to the fixed torus of the marked
component of a split cameral cover. The file states these propositions and
proves none of them.

## Finite étale sections

`FiniteEtaleSections Y G`, for a scheme \(Y\) over a field \(k\) and a
commutative group scheme \(G\) over \(Y\), asks for a commutative group
scheme \(F\) over \(\operatorname{Spec} k\) that is finite and étale, with
group isomorphisms
\[ e_S : \operatorname{Hom}_Y(Y \times_k S,\, G) \;\cong\; F(S) \]
for every scheme \(S\) over \(k\), natural in \(S\): for \(f : S' \to S\),
\(e_{S'}\) of the pullback of a section along \(Y \times_k f\) is
\(f\) composed with \(e_S\) of that section. Here \(Y \times_k S\) is
`family Y S` and the pullback is `(Over.pullback Y.hom).map f`.

The sections of \(G\) on \(Y \times_k S\) are the automorphisms of every
\(G\)-torsor on \(Y \times_k S\). The condition therefore says that the
inertia of the Picard stack of \(G\)-torsors on \(Y\) is the constant finite
étale group \(F\). This is the Deligne–Mumford property in Lemma 4.8.4. In
Ngô's setting \(F\) is the fixed torus \(T^{\widetilde W_a}\). A section of
\(J^\flat_a\) on \(Y \times_k S\) is a \(\widetilde W_a\)-equivariant map to
\(T\) from the marked component times \(S\). Since the component is proper and
connected, such a map comes from an \(S\)-point of \(T^{\widetilde W_a}\).

## The named premise

`NormalizedPicardPremise` is a proposition that the module uses only as a
hypothesis. Its data are as follows.

* \(Y\) is a scheme over an algebraically closed field \(k\) that is smooth
  of relative dimension one, proper and geometrically connected.
* \(p : Z \to Y\) satisfies `CurveProperties p Y.hom`. So \(p\) is finite,
  flat, surjective and locally of finite presentation, \(Z\) is integral,
  and \(Z\) is proper and smooth of relative dimension one over \(k\).
* `E : UnitRestriction p J` says that \(J\) represents the units on \(Z\),
  that is the Weil restriction of \(\mathbb G_m\) along \(p\).
  `U : PowerCoordinates J K I` exhibits \(K\) as \(J^I\) for a finite index
  set \(I\), and \(b\) is a basis of a lattice \(N\) indexed by \(I\). So \(K\)
  is the Weil restriction of the split torus with cocharacters \(N\).
* \(G\) is a finite group whose order is a unit in \(k\). It acts on \(Z\) over
  \(Y\) by \(\sigma\) and on \(N\) by \(\rho\), and
  `Q : PowerCoordinates K V G` exhibits \(V\) as \(K^G\).
* The group \(J^\flat\) = `Q.fixedGroup (E.inducedAction σ U b ρ)` is the
  kernel of the coboundary \(K \to V\). It is the group of fixed points of the
  action of \(G\) on \(K\), by pullback along deck transformations and by the
  matrices of \(\rho\) on cocharacters. This is the description of
  Corollary 4.8.1.

The premise says the following. Suppose \(J^\flat \to Y\) is affine and
smooth and `FiniteEtaleSections Y J♭` holds. Then there is
`R : UnframedPicardRepresentation Y J♭` with `ProperNeutralPicard R`. So the
fppf sheaf of isomorphism classes of \(J^\flat\)-torsors on the families
\(Y \times_k S\) is represented by a smooth commutative group over \(k\) whose
group law is the contracted product. That group has a relative identity
component, in the sense of `IsRelativeIdentityComponent`, which is proper over
\(k\).

The mathematics behind the premise is Proposition 4.8.2(2) and Lemma 4.8.4.
The stack of \(J^\flat\)-torsors on the proper curve \(Y\) is algebraic and
smooth, since \(J^\flat\) is smooth and the obstructions lie in
\(H^2\) of a curve. When its inertia is the finite étale group \(F\),
rigidifying by \(F\) gives a smooth group algebraic space over \(k\), and such
a space is a scheme. By Proposition 4.8.2(2), its neutral component is an
abelian variety. Up to isogeny it is a factor of the Picard variety of the
smooth projective curve \(Z\). The inclusion \(J^\flat \to K\) followed by the
norm is multiplication by \(|G|\), and \(|G|\) is invertible in \(k\).

## Application to the marked component

`NormalizedProperNeutralStatement` asserts that `NormalizedPicardPremise`
implies the conclusion for the normalized fixed torus of `ComponentFixedNorm`.
The premise is used at the universe levels `u, d, u, max u w`. The data are
as follows.

* `A : SplitComponent X π F α hπ a t r L` is the marked component of the split
  cameral cover over a geometric point \(s\) of the base. \(X\) is smooth of
  relative dimension one, proper and geometrically connected over the base.
* \(Y\) is `Over.mk (projection X (Over.mk s))`, the fibre curve over \(k\).
* `E : UnitRestriction A.projection.left J`, `U : PowerCoordinates J K I`,
  a basis \(b\) of the cocharacters and `Q : PowerCoordinates K V L.2` are
  given, with \(J\) and \(V\) affine and smooth.
* \(J^\flat\) is `Q.fixedGroup (A.fixedAction δ E U b)`. Here
  `SplitComponent.fixedAction` lets the stabilizer `L.2` of the component act
  on \(K\) through deck transformations and its Weyl matrices on cocharacters.

Assume that the projection of the component satisfies `CurveProperties` over
the fibre curve, that the order of `L.2` is a unit in \(k\), and that
`FiniteEtaleSections Y J♭` holds. Then there is an
`UnframedPicardRepresentation Y J♭` with `ProperNeutralPicard`. The statement
does not assume the remaining hypotheses of the premise. \(Y\) inherits the
curve properties from \(X\) by base change. \(J^\flat\) is affine and smooth
because it is the fixed group of an action of a group of order invertible in
\(k\) on the smooth affine group \(K\).
