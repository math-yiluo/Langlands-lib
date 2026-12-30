# Compact subgroups for simultaneous Iwasawa charts

`SemistandardCompactStatement` is a geometric input for the common compact
subgroup in `RationalChambers` and the inverse image condition in
`DescentFace`. Fix a connected reductive group $G$ over a nonarchimedean
local field $F$ and a maximal split torus $i:S\to G$. The statement asks
for one subgroup $K$ of $G(F)$ with the following properties, collected in
`SemistandardCompact i K`.

* $K$ is compact, open and maximal among compact subgroups.
* $G(F)=P(F)K=KP(F)$ for every algebraic parabolic subgroup $P$.
* Each relative Weyl class has a representative in $K$.
* For every cocharacter $\xi$ of $S$, if $m$ centralizes $i\circ\xi$
  and $u$ lies in its dynamic unipotent radical, then $mu$ belongs to
  $K$ exactly when both factors do.
* `HasChamberLieLattice i K` gives a full lattice in the Lie algebra of
  $G$ over the valuation ring, preserved by $\operatorname{Ad}(K)$.
  For every $\xi$, every vector of the lattice is a sum of two lattice
  vectors supported on weights pairing positively and nonpositively
  with $\xi$, respectively.

The same properties must hold in **each** Levi $j:M\to G$ representing
the dynamic centralizer of some such cocharacter, with torus $s$ satisfying
$j\circ s=i$ and compact subgroup $j^{-1}(K)$ on rational points. The
lattice can be chosen separately for each group. The sign condition allows
a root and its double to occur together. It gives the projections needed
for estimates on radical blocks of the adjoint representation.

This is a derived formulation of properties of a special vertex in the
apartment of $S$. The compact and product conditions combine
`AvailableSpecialLeviCompactStatement`, `AvailableIwasawaStatement` and
the compact splitting in `SemistandardParabolicSplitting`. A generic
refinement of $\xi$ makes its centralizer standard without moving the
vertex. The lattice condition comes from the root lattice sum in
`ParahoricBuildingData.LieFiltrationData.lieFiltration_eq_sup_rootLie`
and the equivariance in `lieFiltrationData_isAdjointCompatible`.
All positive multiples of a root have the same sign on a cocharacter.

The module also proves `SemistandardCompact.factor`. For given
`LeviCoordinates`, write a point as $pk$ by the first product equality
and apply the inverse of the scheme multiplication isomorphism to $p$.
The Levi point map and radical image of the chart then give the required
$muk$ factorization with the new compact subgroup. This argument imposes
no condition on the compact subgroup initially used in the chart.
