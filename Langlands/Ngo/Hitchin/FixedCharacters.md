# Points of the fixed group as equivariant characters

Let $p : Z \to Y$ be a cover with a finite group $G$ of deck transformations,
and let $J$ be a commutative group scheme over $Y$ representing units on the
cover. Let $K = J^I$ be a power of $J$, indexed by a basis of a cocharacter
lattice $N$ on which $G$ acts. The group $G$ then acts on $K$ by deck
pullback combined with the matrices of its action on $N$
(`UnitRestriction.inducedAction`, in `Langlands/Ngo/Hitchin/InducedAction.lean`).
Its fixed group `PowerCoordinates.fixedGroup` (in
`Langlands/Ngo/Hitchin/FixedNorm.lean`) is the group of $G$-fixed points of
the Weil restriction along $p$ of the split torus with cocharacter lattice
$N$. When $Z$ is the normalized cameral cover, this is the finite type Néron
model $J^\flat$ of the regular centralizer used in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.8.1. This module describes the points of that fixed group
over any test scheme as the characters of the dual lattice $M$ that are
equivariant for the contragredient action of $G$. In this form the points can
be compared with the equivariant characters `FixedWeil.points` of
`Langlands/GroupScheme/FixedWeil.lean` and the induction statements of
`Langlands/GroupScheme/FixedWeil/Induction.lean`.

## Characters in a basis

Let $I$ be a finite type, $b = (b_i)_{i\in I}$ a $\mathbb Z$-basis of the
abelian group $N$, and $e : M \cong \operatorname{Hom}(N,\mathbb Z)$ a
perfect pairing, written $\langle m, n\rangle = e(m)(n)$. Let $U$ be a
commutative group.

- `dualCharacter b e i` is the character $b_i^\vee = e^{-1}(b_i^*)$ dual to
  the basis element $b_i$, so $\langle b_i^\vee, b_j\rangle = \delta_{ij}$.
- `dual_expand` states $m = \sum_i \langle m, b_i\rangle\, b_i^\vee$.
- `character_expand` states that a homomorphism
  $\chi : M \to U$ (with $M$ written multiplicatively) satisfies
  $\chi(m) = \prod_i \chi(b_i^\vee)^{\langle m, b_i\rangle}$, and
  `character_ext` that $\chi$ is determined by the values $\chi(b_i^\vee)$.
- `basisCharacters b e : (I → U) ≃* (Multiplicative M →* U)` sends
  $u = (u_i)$ to the character $m \mapsto \prod_i u_i^{\langle m, b_i\rangle}$;
  its inverse sends $\chi$ to $(\chi(b_i^\vee))_i$. `basisCharacters_dual`
  records $\chi_u(b_i^\vee) = u_i$, and `basisCharacters_map` records that
  applying a homomorphism $f : U \to U'$ to the coordinates composes the
  character with $f$.

For an endomorphism $f$ of $N$, `transpose e f` is the transpose
$f^{t} : M \to M$, $f^{t}(m) = e^{-1}(e(m)\circ f)$, characterized by
$\langle f^{t} m, n\rangle = \langle m, f n\rangle$. `transpose_transpose`
states $f^{t}(g^{t} m) = (g\circ f)^{t}(m)$. For a representation
$\rho$ of a group $G$ on $N$, `contragredient e ρ : G →* (M ≃ₗ[ℤ] M)` is the
contragredient representation $g \mapsto \rho(g^{-1})^{t}$
(`contragredient_apply`). `transpose_contragredient` and
`contragredient_transpose` state that $\rho(g)^{t}$ is its inverse.

## Points of the power

In the second part, $p : Z \to Y$ is a morphism of schemes, `E : UnitRestriction p J`
identifies $T$-points of the commutative group scheme $J$ over $Y$ with
$\Gamma(T\times_Y Z, \mathcal O)^\times$, naturally in the test $T$ over $Y$,
`D : PowerCoordinates J K I` exhibits $K$ as the power $J^I$, and
$\sigma : G \to \operatorname{Aut}(Z/Y)$ is an action by automorphisms over
$Y$, with $G$ finite. Write $T_Z = T \times_Y Z$.

- `pointsHom f T` is composition with a homomorphism $f$ of group schemes,
  as a homomorphism of groups of $T$-points (`pointsHom_apply`).
- `unitCoordinates E D T : (T ⟶ K.X) ≃* (I → Γ(T_Z, ⊤)ˣ)` sends a point
  to its coordinates, the units attached by `E` to its components
  (`unitCoordinates_apply`). `unitCoordinates_natural` states that
  restricting a point along $t : T' \to T$ restricts the units along
  $T'_Z \to T_Z$.
- `characterPoints E D b e T` is `unitCoordinates` followed by
  `basisCharacters`: a $T$-point $x$ of $K$ becomes a character
  $\chi_x : M \to \Gamma(T_Z,\mathcal O)^\times$ with
  $\chi_x(b_i^\vee)$ the $i$-th coordinate of $x$. Thus $K$ is the Weil
  restriction along $p$ of the split torus with cocharacter lattice $N$.
  `characterPoints_natural` states the corresponding naturality in $T$.
- `deckUnits σ T g` is pullback of units along the automorphism
  $1\times\sigma(g)^{-1}$ of $T_Z$.

`unitCoordinates_act` computes the coordinates of $x\cdot g$, the point $x$
followed by the induced action of $g$: the $k$-th coordinate is
$\prod_j \operatorname{deck}_g(u_j)^{c_{kj}}$, where $u$ are the coordinates of
$x$ and $c_{kj}$ is the $k$-th coordinate of $\rho(g)b_j$. In terms of
characters, `characterPoints_act` states
$$
\chi_{x\cdot g}(m) = \operatorname{deck}_g\bigl(\chi_x(\rho(g)^{t} m)\bigr).
$$
The Lean proof expands both sides in the dual basis with `character_ext`.

## The fixed group

Let `Q : PowerCoordinates K V G` exhibit $V$ as the power $K^G$, so that the
fixed group of the induced action $a$ is the kernel of the coboundary
$K \to V$, $x \mapsto (x\cdot g - x)_g$.

- `characterPoints_mem_fixedHoms_iff` states that a $T$-point $x$ of $K$ is
  fixed by every $g$ exactly when $\chi_x$ lies in
  `FixedWeil.Induction.fixedHoms (contragredient e ρ) (deckUnits σ T)`, that
  is,
  $$
  \chi_x\bigl(\rho(g^{-1})^{t} m\bigr) = \operatorname{deck}_g\bigl(\chi_x(m)\bigr)
  \qquad (g\in G,\ m\in M).
  $$
  Both directions follow from `characterPoints_act`, substituting
  $m = \rho(g)^{t} m'$ and using that `characterPoints` is injective.
- `mem_coboundary_ker_iff` states that $x$ lies in the kernel of the
  coboundary on $T$-points exactly when it is fixed by every $g$; it follows
  from `PowerCoordinates.fixed_points` and `kernelPointsEquiv`.
- `coboundary_ker_map` states that `characterPoints` carries this kernel onto
  the subgroup of equivariant characters.
- `fixedCharacters E σ D b e ρ Q T` is the resulting multiplicative
  equivalence between the $T$-points of
  `Q.fixedGroup (E.inducedAction σ D b ρ)` and the equivariant characters
  above. It is the composite of `kernelPointsEquiv`, the restriction of
  `characterPoints` to the kernel (`MulEquiv.subgroupMap`) and
  `coboundary_ker_map`. `fixedCharacters_apply` states that a point $y$ of
  the fixed group goes to $\chi_x$ for $x$ its image in $K$.
