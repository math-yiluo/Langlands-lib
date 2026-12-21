# The centralizer of the connected centralizer of a compact element

Let $G$ be a connected real reductive group realized in the units of a
finite-dimensional real algebra $A$, and let $K$ be its maximal compact
subgroup for the chosen Cartan involution. For $u\in K$,
`RealReductiveGroup.mem_connectedCentralizer_of_commute` proves
\[
Z_G\bigl(Z_G(u)^\circ\bigr)\subseteq Z_G(u)^\circ.
\]
The component is taken in the ordinary topology on $A^\times$. The proof
combines the compact exponential theorems in
`Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus` with
the Cartan decomposition and the coordinate criterion in
`Langlands.Representation.RealReductive.CompactElementCentralizer`.

## A connected subgroup through the compact element

The projection onto $K$ in $G\simeq K\times\mathfrak p$ is a continuous
surjection, so $K$ is connected. The realization of $K$ has an invariant
positive form by `isInvariantPositiveForm_compactToUnits_range`.
For a compact connected linear group with such a form,
`exists_connected_selfCentralizing_subgroup` constructs a connected
subgroup $T$ through $u$ with $Z_K(T)=T$.

Indeed, write $u=\exp X$ by `subset_expUnit_image_of_isCompact`. Choose a
maximal commutative subspace $\mathfrak t$ of
$\mathfrak k\cap\ker(\operatorname{ad}X)$. The element $X$ belongs to this
subspace by maximality. Consequently every element of $\mathfrak k$
commuting with $\mathfrak t$ also commutes with $X$, so $\mathfrak t$ is
maximal commutative in $\mathfrak k$ (`exists_isMaximalCommutative_mem`).
The exponential image $T=\exp\mathfrak t$ is a connected abelian subgroup
of $K$ containing $u$. An element of $K$ commuting with $T$ commutes with
all $Y\in\mathfrak t$ by differentiation along $\exp(tY)$. It lies in $T$
by `exists_mem_expUnit_eq_of_commute`.

## The two Cartan coordinates

Since $T$ is connected, contains the identity and centralizes $u$, it lies
in $Z_G(u)^\circ$. Suppose $g$ centralizes $Z_G(u)^\circ$ and write
$g=k\exp X$ with $k\in K$ and $X\in\mathfrak p$. For each $t\in T$,
`commute_cartanMap_iff`
shows that $t$ commutes with $k$ and $\operatorname{Ad}(t)X=X$. Hence
$k\in Z_K(T)=T$. Taking $t=u$ gives $uX=Xu$ in $A$. The one-parameter
subgroup $s\mapsto\exp(sX)$ therefore lies in $Z_G(u)$, putting $\exp X$
in its identity component by `expUnit_smul_mem_identityComponent`.
Both factors of $g$ belong to this component, which is a subgroup.
