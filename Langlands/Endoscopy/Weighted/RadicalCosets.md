# Finite representatives for the radical support

Let $q$ be the residue cardinality. The transverse calculation on a relative line can be reduced to exhibiting $q$ points of a chamber radical at each integral Levi conjugate. This follows by counting cosets with the normalized radical measure.

`LocalLevi.RadicalRepresentatives` for an ambient Lie element $z$ gives points $u_j$ of the first radical indexed by the residue field. Every $\operatorname{Ad}(u_j^{-1})z$ is in the lattice, and $u_j^{-1}u_k$ is integral only when $j=k$. For each nonintegral $u_j$ the second chart must give an `OppositePole` factorization for the specified coroot. `LocalLieFamily.HasRadicalRepresentatives` asks for existence of these data at each integral Levi conjugate of each rational class representative.

The general measure argument in `cosets_exhaust_of_mass_le` takes a subgroup $K$ of mass one, a right $K$-invariant set $S$ of mass at most $N$, and $N$ points in distinct cosets in $S$. The cosets are disjoint measurable left translates of $K$. Their union has mass $N$, and any further point of $S$ outside this union would add a whole coset of mass one. Thus every point belongs to a listed coset.

For a toral cell the shift volume calculation gives integrality of the Levi coordinate as soon as there is a supported point. The shifts have total mass the Levi to ambient discriminant ratio. At an integral Levi coordinate the shift condition is exactly the support condition, which is stable under right multiplication by integral radical points. The measure argument therefore applies when the ratio is $q$. Equivariance of the differential identifies the Levi conjugation in the cell with the ambient one. The inclusion of the base Levi into the chamber Levi and the identification of the two radical descriptions transport the conclusion to the rational chart.

The opposite pole condition passes to the entire coset by changing the integral factor. Consequently `value_of_representatives` gives, for a proper base Levi in relative rank one with invariant frame and integral model, distinct charts, ratio $q$ in every class and the indicated representatives,

$$
 J(b,\chi)= \lVert p_i\rVert(1-q^{-1})\,\mathrm{mass}(b,\chi),
$$

where $p_i$ is the projection of the coroot to the fixed Levi flat. This uses `value_of_oppositePole` and holds for arbitrary class coefficients. The existence of the finite family of representatives is a hypothesis.
