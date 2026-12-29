# Picard chamber counts from measured orbits and geometric truncations

The purpose of `PicardFibre.RowGluing` is to separate the geometry before truncation from the choice of a truncation parameter. Use the rigidified Picard scheme $G$ of `PicardDegreeTwists`, with smooth affine centralizer and geometrically connected marked group. Fix cocharacter coinvariant coordinates on its geometric component group by identifying the unframed Picard components with the coinvariants. Assume the monodromy relations agree with the given elliptic equations. Write $D_N$ for the projected saturated lattice of a row $N$, $i$ for its injection `RelativeDegree.toFull` into the full degree lattice and $\rho:D_N\simeq\Gamma$ for the identification with the lattice in the row coordinates.

## Untruncated geometry

Take measured twisted orbits of scalar $d$ for the chamber cells. A row gluing gives a Frobenius-compatible presentation of an action of $G(\bar k)$ on $M$ by the group and space of these orbits. It includes a Frobenius-invariant integral height $t$ shifting by the full degree of the acting component. The projected real heights $Y_Q$ are indexed by the parabolics. At the chosen base parabolic $P$ we require
$$
 t(z)=i(a)\quad\Longrightarrow\quad Y_P(z)=\rho(a).
$$
For every translate $z$ of a representative in a given cell, the differences $Y_Q(z)-Y_P(z)$ must be the orthogonal projections of the corresponding local height differences at some point of that cell.

For the face specified by $Q_0$ and the parameter $\xi$, the locus consists of the $z$ with $t(z)\in i(D_N)$ and
$$
 \xi\in\operatorname{conv}\{-Y_Q(z)\mid Q_0\subseteq Q\}.
$$
`hit_iff` identifies this condition at the translated representatives with `FullHit` on the based cells for the injection $i\rho^{-1}$. It uses `UnitCoeffLabels` and `based_hit_iff`. In the forward direction, write $t(z)=i(a)$ and use $\rho(a)$ for the height. In the other direction use the inverse image under $\rho$ of the given row height. In both cases the base height and difference hypotheses give the convex hull test at the chosen point of the cell.

## Degree kernel and counts

`Realizes` asks that the geometric points of a scheme with the degree-zero action embed onto this locus, compatibly with the action and Frobenius. Assume the stable generator condition of `PicardDegreeTwists`, so Frobenius acts trivially on components. Define `index` from the glued representative twist by the signed inverse convention of `RepresentativeHits`, using the inclusion of the degree kernel on coinvariants. This agrees with the geometric twist calculation by `twistIndex`. `labelling` uses `fullRestriction` for $G$, and the inclusion of degree-zero points commutes with Frobenius by naturality. With
$$
 \# G_{\mathrm{deg}=0}^{\circ}(k)=b\,(\# k)^r d
$$
the result `fullHits` now gives the measured hit labelling on each such scheme of finite type.

For `InvariantCut.based_of_orbits` use the top of the row and a lattice with a basis. For every parameter in general position assume a separated finite type scheme realizing the cut for the empty face and the projected parameter, with the prescribed property $F$ of its stable trace after transport to the complex numbers. The preceding calculation supplies the hypothesis on masses of `based_of_masses`, with the same index for every parameter. By `card_degree_kernel` and `component_index`, the twist order equals the index of the neutral bottom center in the annihilator of the elliptic equations. The resulting based counts have coefficient $b$ times that order and retain the property $F$. The construction uses the stated presentation, scalar identity and geometric realizations as hypotheses.
