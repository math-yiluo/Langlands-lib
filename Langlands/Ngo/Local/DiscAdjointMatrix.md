# A constant Gram matrix for the adjoint representation

Let $G$ be an affine group scheme over a field $k$ with a split pinning
$p$, and assume `GoodCharacteristic k p.base`. Choose `FiniteCoordinates`
$C$ of size $n$ for the Lie algebra, compatible with maps of coefficient
algebras. `Langlands.Ngo.Local.DiscAdjointMatrixStatement` asserts the
existence of a symmetric $n$ by $n$ matrix $S$ over $k$ with invertible
determinant satisfying the following identities.

For each commutative $k$-algebra $A$ in the same universe, let $B$ be the
image of $S$ over $A$. For every $g\in G(A)$ the adjoint matrix $M$ in
these coordinates satisfies

$$M^{\mathsf T} B M=B.$$

For every $Y\in\mathfrak g(A)$ the tangent matrix $D$ of the adjoint
representation at $Y$ satisfies

$$D^{\mathsf T}B=-BD.$$

This internal result supplies the unimodularity and skew-adjointness
hypotheses of `DiscFlagIndexStatement` over power series rings. The first
identity also controls changes of frame over Laurent series rings. The
application is to the fixed flag problem of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.7, pp. 46–47. The second identity is the
coefficient of the dual number parameter in the first. For empty root
systems the adjoint action is trivial, so the matrix formulation includes
the torus in characteristic two.
