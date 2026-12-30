# Compact openness of the pointwise alcove fixer

Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées* (2009), §§4.2 and 4.4, uses alcove subgroups in the
comparison of Hecke algebras. Here we establish the topological properties
needed to use the pointwise subgroup `Chart.alcoveFixer` of
`FacetHeckeFormula` with Haar measure. The argument derives them from the
chart filtration and the topology of individual fixers.

Write \(L_v(d)\) for the rational Lie lattice of depth \(d\) at \(v\).
For positions \(v,w\) in the same alcove,
`Chart.Coordinates.lattice_le_of_sameAlcove` gives
\[
                 L_v(d)\subseteq L_w(d-1).
\]
Indeed `smul_mem_lattice_of_order` transfers the scalar shift of geometric
bounds to rational lattices by extension of scalars. Take a uniformizer
power of order \(n=\lfloor-d\rfloor+1\). Since \(0<d+n\le1\), it sends
\(L_v(d)\) into the strict depth-zero lattice at \(v\). By
`FacetAlcoveLattice` this lies in the strict depth-zero lattice at \(w\).
Dividing by the same scalar puts the original vector in \(L_w(-n)\),
hence in \(L_w(d-1)\).

`FixerTopology.exists_nhds_alcove` applies the uniform coordinate estimate
`exists_nhds_diff` at \(v\) with factor `scale F 2`. On the resulting
neighbourhood of the identity the adjoint difference \(gX-X\) belongs to
\(L_v(d+1)\) whenever \(X\in L_v(d-1)\). For \(X\in L_w(d)\) the lattice
comparison first gives this input bound at \(v\), then puts the difference
back in \(L_w(d)\). The neighbourhood works simultaneously for every such
\(w\) and every rational \(d\).

For `Chart.isOpen_alcoveFixer` intersect this neighbourhood with its
inverse and the open point fixer of \(v\). This gives preservation in
both directions and zero valuation height. The rational test
`FixesRational.fixesRational`, under the good characteristic, rank,
normalization and realization hypotheses, gives fixation of every
position in the alcove. The subgroup is therefore open and closed.
For regular \(v\) the point \(v\) belongs to its own alcove, so this
closed subgroup lies in the compact point fixer given by
`fullFixerTopology`. This proves `Chart.isCompact_alcoveFixer`.

`Chart.compactOpenAlcoveFixer` bundles the resulting open subgroup and
its compactness proof in `HarishChandraSchwartz.CompactOpenSubgroup`.
Its underlying subgroup is definitionally `C.alcoveFixer t v`, as
recorded by `Chart.compactOpenAlcoveFixer_toSubgroup`. This supplies the
subgroup and compactness data for the convolution corner.
