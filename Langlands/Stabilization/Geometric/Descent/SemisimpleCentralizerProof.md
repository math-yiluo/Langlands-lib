# Reductivity and connectedness of centralizers of semisimple points

`Langlands.Stabilization.Geometric.Descent.semisimpleCentralizer` proves
`Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerStatement`.
Let $F$ be a field of characteristic zero, $G$ a connected reductive group
over $F$ and $x$ a rational point of $G$ that is semisimple in every
finite-dimensional matrix representation. Let $C$ be the full centralizer
`(fullCentralizer hG x).group`, a closed subgroup of $G$ representing the
all-test centralizer of $x$. Then:

1. the identity component of $C$ is connected reductive;
2. if the derived group of $G$ is simply connected
   (`HasSimplyConnectedDerivedGroup G`), then $C$ itself is connected
   reductive.

These are the classical facts on centralizers of semisimple elements. For (2)
see R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math.
Soc. 80 (1968), Corollary 8.5, there for simply connected semisimple groups
over an algebraically closed field.

## Helper results

In the namespace
`Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof`:

- `isTorsionFree_quotient_corootSpan`. Let $K$ be a separable closure of $F$
  and $a$ a choice of maximal torus $T$ of $G$ and simply connected cover of
  the derived group (`AlgebraicFundamentalGroup.Choice`). If the derived group
  of $G$ is simply connected, then for every root datum $P$ of the base change
  $T_K \to G_K$, the quotient $X_*(T_K)/\mathbb Z\Phi^\vee$ is torsion-free.
  Take an actual cocenter $G \to D$, the quotient of $G$ by its derived
  subgroup (`Geometry.Building.Kottwitz.nonempty_cocenter`). Then
  `Geometry.Building.Kottwitz.cocenterCocharacterEquiv` identifies
  $X_*(T_K)$ modulo the image of the cocharacters of the simply connected
  preimage torus with $X_*(D_K)$. That image is the coroot span
  (`AlgebraicFundamentalGroup.Choice.corootImage_eq_corootSpan`). The
  cocharacter lattice of the torus $D_K$ is torsion-free
  (`RationalCocharacterLift.torsionFree_cocharacterLattice`).
- `connectedSpace_of_simplyConnected`. If the derived group of $G$ is simply
  connected, every smooth affine closed subgroup $C$ representing the
  centralizer of $x$ has connected underlying space.

## Proof of `connectedSpace_of_simplyConnected`

Let $K$ be an algebraic closure of $F$ and $b : \operatorname{Spec} K \to
\operatorname{Spec} F$ the base change map, which is surjective
(`fieldExtension_fpqc`). Connectedness of $C$ follows from connectedness of
$C_K$ (`connectedSpace_of_baseChange`).

1. The base change $x_K$ is semisimple in every matrix representation of
   $G_K$. Choose a closed embedding of $G$ into $\mathrm{GL}_n$. The matrix of
   $x_K$ in its base change is the image of the matrix of $x$, hence
   semisimple
   (`SemisimplePointCentralizer.isSemisimple_toLin'_map`), and
   `Stabilization.Geometric.semisimple_of_closed_matrix` extends this to every
   matrix representation. By `semisimplePointMaximalTorus`, $x_K = j'(t')$ for
   a maximal torus $j' : T' \to G_K$ and a rational point $t'$ of $T'$.
2. The base change of $j : C \to G$ is a closed subgroup representing the
   centralizer of $x_K$ (`pointCentralizer_baseChange`).
3. Choose $a$ as above. The base change $i_K : T_K \to G_K$ of its maximal
   torus is a split maximal torus
   (`AlgebraicFundamentalGroup.Choice.isMaximalSplitTorus_baseChange`, with
   all tori split over $K$ by `toriAreSplit_of_isSepClosed`).
   `rootDatumExistence` gives a reduced root datum $P$ of $i_K$, and
   `isTorsionFree_quotient_corootSpan` shows that its coroots span a saturated
   sublattice.
4. `maximalTorusConjugacy` gives a rational point $g$ of $G_K$ and an
   isomorphism $\varphi : T' \cong T_K$ with
   $\operatorname{inn}(g) \circ j' = i_K \circ \varphi$. Conjugation by $g$
   carries $x_K$ to $i_K(\varphi(t'))$. It carries $C_K$ to a closed subgroup
   representing the centralizer of that point
   (`isRepresentedBy_pointCentralizer_comp_iso`, `IsClosedSubgroup.comp_iso`).
5. `SteinbergCentralizer.connectedSpace_of_isRepresentedBy` shows that $C_K$
   is connected.

## Proof of the statement

For (1), apply `GroupScheme.semisimplePointCentralizerReductive` to the closed
representative `fullCentralizer hG x`. For (2), $C$ is connected by
`connectedSpace_of_simplyConnected`. Its identity morphism is then an open and
closed immersion from a connected group, so
`IdentityComponent.isoOfIsOpenImmersion` identifies $C$ with its identity
component. `IsConnectedReductive.of_iso` transfers (1) to $C$.
