# Selected local orbits on determinant norm one

This module applies `hasKPOrbitProjection_tail` to the group $G$ of adelic invertible matrices of determinant norm one over a number field. Take positive rank $r$, a finite set $S$ of places, and $\delta\in G$. The set $S$ may include archimedean places. Write $A$ for the centralizer of $\delta$ in $G$ and $H_v$ for the centralizer of $\delta_v$ in $\mathrm{GL}_r(K_v)$.

`kpOrbitInsert` fills the coordinates outside $S$ by the identity. Its continuity follows by first working in the restricted product with integral condition on the complement of $S$. `kpOrbitNormalize` uses the split scalar section from `KPSplitCentreQuotientGeometry` to remove the determinant norm. The resulting insertion is the analogue for several places of the construction in `KPTracePlaceSplit`. `kpOrbitEval` is continuous evaluation and `kpAdelicOrbitCoordinates` is the induced map

$$
A\backslash G \longrightarrow \prod_{v\in S} H_v\backslash\mathrm{GL}_r(K_v).
$$

For $B$ a compact subset of the full adelic general linear group, trivial in the coordinates in $S$, `kpAdelicOrbitTail` consists of classes represented by the normalized products of inserted matrices with members of $B$.

`hasKPOrbitProjection_adelic` assumes Hausdorffness, local compactness and second countability of the selected local groups. For any right-invariant measure on $A\backslash G$ finite on compact sets, the coordinate map on the measure restricted to `kpAdelicOrbitTail` satisfies `HasKPOrbitProjection`. Indeed, normalization changes a selected coordinate by a central element, as one sees by testing commutation against an adelic matrix concentrated at the place in question. Thus normalized insertions carry the product of the local centralizers into the global one. Before normalization the inserted coordinates and the elements of $B$ commute by disjoint support, and normalization is a homomorphism. These facts give the hypotheses of `hasKPOrbitProjection_tail`. In particular `HasKPOrbitProjection.factor` can use the same scalar for different products of local functions on this restriction.
