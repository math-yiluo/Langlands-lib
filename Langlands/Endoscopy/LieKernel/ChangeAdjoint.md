# Endomorphisms of the Lie algebra commuting with the rational adjoint action

Let $G$ be a reduced affine group scheme locally of finite type over a field $F$.
Assume its rational points are dense (`HasDenseRationalPoints F G.X`).
Let $\tau$ be an $F$-linear endomorphism of the rational Lie algebra
$\mathfrak g=\operatorname{Lie}(G)(F)$ that commutes with the adjoint action of
$G(F)$. The module `Langlands.Endoscopy.LieKernel.ChangeAdjoint` proves two results.

- The endomorphism commutes with every inner derivation, so
  $\tau[y,x]=[y,\tau x]$ (`ChangeAdjoint.map_lie`).
- If $\tau$ is invertible, it preserves the scheme-theoretic centralizer of each
  Lie element. Thus $Z_G(\tau x)=Z_G(x)$ as subfunctors of $G$
  (`ChangeAdjoint.elementCentralizer_map`, stated for `Lie.elementCentralizer`).

For a connected reductive group over a nonarchimedean local field,
`ChangeAdjoint.reduced_dense` proves reducedness and density of rational points.
Smooth schemes over a field are reduced
(`SmoothReducedProof.isReduced_of_smooth_over_field`), and rational points are dense
by `hasDenseRationalPoints_of_localField`.

The commutation hypothesis concerns rational points only. Density allows us to
extend the commutation relation to points with values in arbitrary $F$-algebras,
as needed for brackets and centralizer schemes.

## Coordinates

Under the affineness and local finite type hypotheses, `Lie.finiteCoordinates G`
provides finite Lie coordinates (`Lie.FiniteCoordinates`). Over $F$ they give
$\mathfrak g\cong F^d$ via `ChangeAdjoint.baseEquiv`. Let $T$ be the matrix of
$\tau$ in these coordinates (`ChangeAdjoint.coordMatrix`), and let
$\rho:G\to\mathrm{GL}_d$ be the coordinate
adjoint representation (`Lie.adjointRepresentation`). For a vector $v\in F^d$
consider the two morphisms of schemes $G\to\mathbb A^d$
$$
g\mapsto\rho(g)\,Tv\quad(\texttt{slicePoint}),\qquad
g\mapsto T\,\rho(g)\,v\quad(\texttt{linearSlicePoint}).
$$
`ChangeAdjoint.baseEquiv_smul` identifies the rational adjoint action in coordinates
with $\rho$ at the corresponding affine point, so `affineMatrix_rational_comm`
says that the two morphisms agree on rational points.

## Density

`ChangeAdjoint.slicePoint_eq`. For $G$ reduced with dense rational points, two
morphisms to the separated scheme $\mathbb A^d$ that agree on rational points are
equal (`hom_ext_of_denseRationalPoints`). Hence the two morphisms above are equal,
and evaluating at an arbitrary affine point $g\in G(A)$ gives
`ChangeAdjoint.affineMatrix_comm`:
$$
\rho(g)\,T=T\,\rho(g)\quad\text{on }A^d,\ \text{for every $F$-algebra }A .
$$

## Brackets

`ChangeAdjoint.tangentMatrix_comm` applies `affineMatrix_comm` to the dual numbers
$A=F[\varepsilon]$ and the point $1+\varepsilon y$ of $G(F[\varepsilon])$ defined by
$y\in\mathfrak g$. Its matrix is $1+\varepsilon\,d\rho(y)$
(`Lie.affineMatrix_lieKernel_eq`), and the $\varepsilon$-components give
$d\rho(y)\,T=T\,d\rho(y)$. Since the differential of the adjoint representation is
the bracket, $d\rho(y)$ is the matrix of $\operatorname{ad}y$
(`Lie.adjointKernelDifferential_mulVec_base`), and `ChangeAdjoint.map_lie` follows.

## Element centralizers

An $A$-point $h$ of $G$ lies in $Z_G(x)$ exactly when the adjoint action of $h$ fixes
the scalar extension $x_A$ of $x$ (`Lie.mem_elementCentralizer`,
`Lie.commute_constant_iff`, `Lie.mem_elementCentralizer_adjoint_iff`, combined in
`commute_constant_iff_adjoint`). In coordinates the adjoint action of $h$ is
$\rho(h)$ (`equiv_adjoint`) and $(\tau x)_A$ has coordinates $T\cdot x$
(`equiv_lieKernelMapLinear`). So if $\rho(h)x=x$ then
$\rho(h)Tx=T\rho(h)x=Tx$ by `affineMatrix_comm`; this is
`ChangeAdjoint.adjoint_fixed_map`. Applied to $\tau$ and to $\tau^{-1}$ (which also
commutes with the rational action) it gives the two inclusions of
`elementCentralizer_map`.
