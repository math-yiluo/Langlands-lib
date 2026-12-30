# Matrix charts for all rational Levi spaces of a triplet

`LeviChartStatement` connects the rational Levi spaces of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue I*, I.3.1,
pp. 52–55, to the matrix coordinates for the dual subgroups in I.3.3,
p. 59. The construction works over a characteristic-zero field with a
continuous homomorphism from a topological group $W$ to its absolute Galois
group, in particular for a local Weil group.

Given a triplet in pinned coordinates, there is one closed ambient matrix
chart with reductive model and no nontrivial normal unipotent subgroup of
the dual. For each rational Levi space $A$ it admits an adapted pinning $p$
and compatible `LeviChart` data for every pinning $q$ of the Levi. In both
ambient and Levi pinning data, the maximal torus and its inclusion are
defined over the ground field. Chambers and root vectors may be geometric.
The induced Levi pinning of $p$ itself gives one choice of $q$.

A `LeviChart` records a dominant Galois- and twist-invariant dual
cocharacter with zero roots given by the transported Levi face. It realizes
the complex dual Levi as the full scheme centralizer with the prescribed
torus map on points. The matrix subgroup is the full commutant of the
cocharacter inside the ambient extension, computed on the matrix factor.
It is closed, contains the given section of $W$, has a reductive model and
satisfies both `DefiningCocharacter` and `IsJointLevi`.

`LeviChart.chart` is an actual `MatrixChart` for the induced automorphism
of the Levi group. Its dual representation is the restriction along the
closed embedding. The Weil section and twist matrix are exactly those of
the ambient chart.
