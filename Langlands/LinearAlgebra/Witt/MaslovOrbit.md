# Maslov indices on polygons and symplectic orbits

The references are Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2–A.3, pp. 77–78. The indices use finite-dimensional spaces over fields of characteristic different from two. `isometryGroup η` from `Langlands.LinearAlgebra.Symplectic` is the symplectic group for a nondegenerate alternating pairing $\eta$. The underlying formulas for the indices extend to arbitrary pairings and subspaces.

## Polygons

`maslovPolygon η L M rest` implements Definition A.2.8 on an ordered list of vertices beginning with $L,M$. For $N$ followed by a list $s$, the recursion takes the sum of $\tau(L,M,N)$ and the value on $L,N,s$. The empty remaining list contributes zero, so the three-vertex index agrees with `maslov`. For four vertices the sum is $\tau(L,M,N)+\tau(L,N,P)$.

## The relative and graph functions

The image `translate g L` is $gL$. It is Lagrangian if $L$ is, because applying $g$ preserves all pairings and every vector has a preimage. `maslov_translate` specializes `maslov_map` to these images. The function of Lemma A.3.1 is
\[
\operatorname{relativeIndex}(g,h)=\tau(L,gL,ghL).
\]
For $\Gamma_g=\{(v,gv)\}$, `graphIndex` is the value $\tau(\Gamma_1,\Gamma_g,\Gamma_{gh})$ computed with `doubled η`, the orthogonal sum $(-\eta)\oplus\eta$ in Lemma A.3.3(2). This is a sign convention for the actual class.

The doubled pairing is alternating by evaluation on the diagonal and nondegenerate by testing vectors on the two axes. For a vector $(x,y)$ orthogonal to the graph, $\eta(gz,y)=\eta(z,x)=\eta(gz,gx)$ for every $z$. Surjectivity and nondegeneracy imply $y=gx$. The reverse inclusion follows from preservation of $\eta$. Negating the pairing preserves its orthogonal complements. This gives the Lagrangian assertion also for $\eta\oplus(-\eta)$ in Lemma A.3.3(1).

`secondFactor η` sends $g$ to $(1,g)$. It is injective by evaluation at $(0,v)$. This action takes $\Gamma_h$ to $\Gamma_{gh}$, giving `graphIndex_eq_relativeIndex` by substitution in the two formulas. The module defines these functions with values in `QW k` and proves the pullback identity. The normalized cocycle laws and the quotient of the coefficient group are separate assertions.
