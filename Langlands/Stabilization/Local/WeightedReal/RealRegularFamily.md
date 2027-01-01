# Testing a family of real points by regular functions

Let $G$ be an affine real group scheme, $X$ any set and $S$ a real subalgebra of functions $X\to\mathbb R$. For $g:X\to G(\mathbb R)$, `RegularIn S g` means that $x\mapsto f(g(x))$ belongs to $S$ for every $f$ in the affine coordinate ring of $G$. In particular, $X$ need not have a scheme structure.

`RealRegularFamilyStatement` says that a family with this property has all entries of $\rho(g(x))$ and its inverse in $S$ for every algebraic matrix representation $\rho$. If $\rho$ is a closed immersion, the converse holds. The inverse entries are included because the presentation of the general linear group uses the coordinates of two mutually inverse matrices.

This is an internal reduction for tracking matrix coefficients through unipotent displacement, as in Arthur, *The local behaviour of weighted orbital integrals*, §3, pp. 236–239. Its algebraic source is the surjectivity of the map on global functions for a closed immersion of affine schemes. The regular function formulation allows a change of embedding, for instance from unitriangular coordinates on a radical to the restriction of an ambient representation. The statement concerns membership in an algebra and gives no estimate of the coefficients.
