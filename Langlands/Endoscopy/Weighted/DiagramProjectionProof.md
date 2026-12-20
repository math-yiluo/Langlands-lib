# Proof of the character square of a twisted torus diagram

`Langlands.Endoscopy.Weighted.diagramProjection` proves
[`DiagramProjectionStatement`](DiagramProjection.md), the character form of
the comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.3 (p. 151) and §6.3 (pp. 170–173). The proof is linear algebra on the
lattices of the diagram. It uses `DiagramAmbient.transpose_centers` from
`Langlands.Endoscopy.Weighted.DiagramProjection` and the lemmas
`DiagramIsogeny.pairing_ratMap` and `DiagramIsogeny.pairing_injective` from
`Langlands.Endoscopy.Weighted.DiagramIsogenyProof`.

Notation: $L$ and $H$ are the two ambient based data, $A$ and $B$ the covers,
$\pi$, $f$, $e_1$, $e_2$ the maps of `DiagramTorusMaps`, $h$ the identification
$Y_H\cong Y_E$ of `DiagramAmbient` and $g$ its inclusion of the cocharacters
of $G$. Write $\langle\ ,\ \rangle$ for the integral perfect pairing of a based
datum, and $\psi_*$, $\psi^*$ for `ψ.push` and `ψ.pull`. The subscript
$\mathbb Q$ denotes $\mathbb Q\otimes_{\mathbb Z}-$.

## Characters of a cover

Let $m:Y_A\to Y_L$ be injective with image the coroot lattice
$Y_L^{\rm sc}$ of $L$ (`corootLattice L`). `coverEquiv` is the resulting
isomorphism $Y_A\cong Y_L^{\rm sc}$, and `coverCharacters` is the composite

$$
  X_A \xrightarrow{\ x\mapsto\langle x,-\rangle\ } \operatorname{Hom}(Y_A,\mathbb Z)
      \xrightarrow{\ \lambda\mapsto\lambda\circ m^{-1}\ }
      \operatorname{Hom}(Y_L^{\rm sc},\mathbb Z),
$$

the first map being `LinearMap.toPerfPair` of the perfect pairing of $A$.
`coverCharacters_spec` proves `CoverCharacters L A m` for it. The
restriction of a character $\chi$ of $L$ is
$x=e^{-1}(\chi|_{Y_L^{\rm sc}})$, so $e(x)=\chi|_{Y_L^{\rm sc}}$. Evaluating
both sides at $m(y)$ gives $\langle x,y\rangle=\langle\chi,m(y)\rangle$.

For the first cover, $m=e_1$. It is injective by `DiagramTorusMaps.inj₁`, and
its image is the coroot lattice of $L$ by `DiagramAmbient.firstCover`. For the
second cover, $m=h^{-1}\circ e_2$. It is injective by `inj₂` and because $h$ is
an isomorphism, and its image is the coroot lattice of $H$ by
`DiagramAmbient.secondCover`. These give $e_1$ and $e_2$ in the statement.

## The square

The condition `centers` of `ProjectionSquare` is
`DiagramAmbient.transpose_centers`.

For the condition `restriction` (`DiagramProjection.restriction`), fix a
character $\chi$ of $L$ and put $u=\operatorname{res}_B((\varphi\chi)_1)$ and
$v=\operatorname{res}_A(\chi)$. The rational pairing of $A$ is injective in the
character variable (`DiagramIsogeny.pairing_injective`). It therefore suffices
to show that $\langle\psi^*u,z\rangle=\langle v,z\rangle$ for all
$z\in Y_{A,\mathbb Q}$. By linearity
(`TensorProduct.inductionOn`), it suffices to take $z=1\otimes y$ with
$y\in Y_A$.

Since $\mathbb Q\otimes Y_B$ is the localization of $Y_B$ at the nonzero
integers, there are an integer $s\neq0$ and $y'\in Y_B$ with
$s\,\psi_*(1\otimes y)=1\otimes y'$ (`exists_zsmul_eq_ratMap`, from
`IsLocalizedModule.surj`). Then $\psi_*^{-1}(1\otimes y')=s(1\otimes y)$.
The condition `project` of `IsDiagramIsogeny`, applied to $y'$, becomes

$$
  s\,(1\otimes e_1(y)) = 1\otimes \pi f e_2(y')
  \quad\text{in } \mathbb Q\otimes Y_L .
$$

Pairing with $1\otimes\chi$ gives
$s\langle\chi,e_1y\rangle=\langle\chi,\pi f e_2 y'\rangle$. The transpose
equation `IsDiagramTranspose` at $a=h^{-1}(e_2y')$ and the central argument
$b=0$ gives
$\langle\chi,\pi f e_2y'\rangle=\langle(\varphi\chi)_1,h^{-1}e_2y'\rangle$.
Using the transpose property of $\psi$, the choice of $y'$ and the two
`CoverCharacters` identities,

$$
 s\,\langle\psi^*u,1\otimes y\rangle
   = \langle u, 1\otimes y'\rangle
   = \langle(\varphi\chi)_1,h^{-1}e_2y'\rangle
   = s\,\langle\chi,e_1y\rangle
   = s\,\langle v,y\rangle .
$$

Since $s\neq0$, $\langle\psi^*u,1\otimes y\rangle=\langle v,y\rangle$.

## Scope

The proof uses only the conditions `firstCover`, `secondCover` and the
injectivity of $e_1$, $e_2$ for the two cover identifications, and only the
condition `project` of `IsDiagramIsogeny` for the square. It does not use the
coroot and root conditions `push` and `pull` of `IsDiagramIsogeny`. The value of
$(\varphi\chi)_2$ enters only through `transpose_centers`.
