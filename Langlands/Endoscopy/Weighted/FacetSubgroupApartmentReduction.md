# Rational motion by a subgroup from two toral criteria

`facetSubgroupApartmentReduction` proves the conditional implication
`FacetSubgroupApartmentReductionStatement`. Its inputs are the two
single-group statements `FacetToralDetectionStatement` and
`FacetToralDescentStatement` in `FacetToralApartment`. Its conclusion is
`FacetSubgroupApartmentStatement` in `FacetSubgroupCarryInputs`, the part
of the chart descent concerning the absolute Lie bounds. This is a
reduction internal to the chart formulation of `FacetSubgroupCarryStatement`.
It does not prove either toral criterion.

## Pullback to the subgroup

Write $E=C.\mathrm{rechart}(g)$, $K=F^{\mathrm{sep}}$, and write
$B_C(v,d)$ for the subset defined by the split bounds. For the given
morphism $i:M.G\to C.G$ and rational point $n$ of $C.G$ use the linear map

$$
  j=\operatorname{Ad}(n^{-1})\circ\operatorname{Lie}(i).
$$

`SubgroupApartment.pullback_galois` proves that $j$ commutes with the
absolute Galois group, using naturality of the differential and of the
adjoint action and the fixedness of $n$. For the geometric witness $a$ in
the hypothesis, `SubgroupApartment.pullback_iff` proves

$$
  L_d:=\operatorname{Ad}(a)^{-1}B_M(v,d)=j^{-1}B_C(v,d).
$$

Indeed, the differential identifies the bounds on $M$ with the pullback
of the bounds on $E$ by `Chart.Restricts.splitBound_map_iff`. It intertwines
$\operatorname{Ad}(a)$ with $\operatorname{Ad}(i(a))$. Apply the geometric
witness equation to $jY$ and cancel $n$ against $n^{-1}$.

## Tame presentation and descent

Admissibility gives the position equations for $C$ and the tame values of
$v$. The former give Galois stability by `Chart.Realizes.position_iff`,
which passes along $j$. For the latter, `SubgroupApartment.presentation`
composes the split coordinates of $C$ with $j$. The toral linear forms
evaluate on a finite generating set of the character lattice, and their
shifts are zero. The remaining forms are the root coordinates with shifts
$v(\alpha)$. `PositionDescent.toral_bound_iff` extends the inequalities on
the generators to all characters. On a vector fixed by the automorphisms
fixing the tame field, equivariance of $j$ and
`PositionDescent.coords_mem_of_fixed` put all of these values in the tame
field. Thus $L$ has a tame presentation independently of the field of
definition of $a$.

Normalization passes to $E$ by recharting and to $M$ by restriction. The
transport on $E$ restricts to one on $M$ by `subsystemTransportStatement`.
The descent input now gives $m\in M.G(F)$ such that
$\operatorname{Ad}(a)\operatorname{Ad}(m^{-1})$ takes the integral toral
vectors into $B_M(v,0)$.

## Returning to the ambient chart

The differential sends $M.\mathrm{expand}(X,0)$ to
$E.\mathrm{expand}(X,0)$ because extending the zero root coordinates by
zero still gives zero. Equivariance and the comparison of bounds therefore
give the toral test for $z=i(a)i(m^{-1})$ in $E$. Absolute detection
supplies $w$ with $B_E(w,d)=\operatorname{Ad}(z)^{-1} B_E(v,d)$. Applying
this equality to $\operatorname{Ad}(i(m)n)X$ cancels $i(m^{-1})i(m)$ and
leaves exactly the hypothesis for $i(a)n$. This proves the required
equivalence at every depth. The argument uses the realized transport on
$E$ and does not need the additional fixedness assumption on $g$.
