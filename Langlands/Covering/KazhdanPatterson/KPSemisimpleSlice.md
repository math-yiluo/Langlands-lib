# Clopen conjugation slices at prescribed semisimple elements

Let $A$ be a nonzero finite-dimensional normed algebra over a perfect, complete,
nontrivially normed ultrametric field $F$. Suppose that left multiplication by
$S$ is semisimple. The theorem `kpSemisimpleSlice_exists` gives a clopen
neighborhood $U$ of $S$ in its centralizer $B$ satisfying `KPSemisimpleSlice`.
The saturation in $A$ is clopen and the map $(g,X)\mapsto gXg^{-1}$ from
$A^\times\times U$ is open. The slice is invariant under $B^\times$, and any
unit transporting a point of the slice to another belongs to $B$. For each
$X\in U$ the intertwiner `sliceIntertwiner X X` is injective on the image of
$\operatorname{ad} S$.

This adapts `exists_lieSemisimpleSliceNeighborhood_mem` from
`LieSemisimpleSliceNeighborhood` to a specified center, allowing $B=A$.
`semisimplePolynomialSelector` gives a continuous equivariant polynomial
selection $r(X)$ on a clopen domain defined by characteristic coefficients.
The values solve a fixed separable polynomial. Jordan–Chevalley uniqueness for
left multiplication gives $r(S)=S$. In $B$ take the locus where $r(X)=S$.
Equivariance forces the transporter condition. The saturation consists exactly
of the points of the domain with $r(X)$ conjugate to $S$, since conjugating the
selected value back to $S$ puts $X$ in its centralizer. Both clopen assertions
follow from `separableRootOrbitClopen`, using centrality of $S$ in $B$.
On the slice $S$ is polynomial in $X$, so an intertwiner commuting with $X$
also commutes with $S$. The kernel and image of $\operatorname{ad} S$ are
complementary, giving injectivity and hence the spanning condition for
`lieConjugationSliceSubmersion`.
