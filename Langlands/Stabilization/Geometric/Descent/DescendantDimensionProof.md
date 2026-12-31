# Strict decrease of derived dimension for a noncentral descendant

`Langlands.Stabilization.Geometric.Descent.descendantDimension` proves
[`DescendantDimensionStatement`](DescendantDimension.md). Assume
`RationalComponentRatioStatement`. Let $q:G\to Q$ be the given global
central extension over a number field, $s\in G_i(F)$ a rational section,
and $H_l$ a component identified with the preimage under $q_i$ of the
neutral centralizer of $q_i(s)$. If $q_i(s)$ is noncentral, then for every
component $H_a$ and every component $G_b$ we have

$$
\dim\operatorname{Lie}((H_a)_{\rm der})
  < \dim\operatorname{Lie}((G_b)_{\rm der}).
$$

This is the dimension step for the descendant in Arthur, *A stable trace
formula II*, §1, pp. 11–12, (1.4), and the first induction alternative
on p. 15 (`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`).
The proof below uses only the algebraic hypotheses of the linked statement.
In particular, the model $H_l$ is already connected reductive.

## Detecting centrality on the derived subgroup

`centralSection_of_derivedSubgroup_le` works over any field. Suppose the
section $s$ of a connected reductive group $C$ commutes with its derived
subgroup on every test scheme. By `reductiveCentralDerivedProduct` there
are a central torus $Z$ and a representative $d:D\to C$ of the derived
subgroup such that multiplication $Z\times D\to C$ is an epimorphism
over the base. The image of each point of $D$ commutes with the pullback
of $s$ by the assumed containment in the point centralizer.
`SecondCenter.commute_of_epi_subgroupProductMap` extends this commutation
to the universal point of $C$, since the torus factor is central. Pullback
along an arbitrary test point then gives `CentralSection s`. This argument
uses no factorization of individual rational points as products.

## The closed inclusion on derived groups

`derivedDimension_lt_of_centralizing` takes a closed inclusion $j:B\to C$
of components whose image centralizes a noncentral $s$ in $C$.
Write $d_B,d_C$ for the derived inclusions. By `IsDerivedSubgroup.map`
and `map_comp` the induced homomorphism $f:B_{\rm der}\to C_{\rm der}$
satisfies $d_C\circ f=j\circ d_B$. The right side is a closed immersion,
so `IsClosedSubgroup.of_comp` makes $f$ a closed immersion. If $f$ were
an isomorphism, the range of $d_C$ would equal the range of $j\circ d_B$
as subgroup functors. Thus all of $C_{\rm der}$ would centralize $s$,
contradicting the centrality criterion above and the hypothesis on $s$.
Both derived groups are smooth, connected and affine by
`CoverPreimage.derivedSubgroup_smooth_connected_affine`. Hence
`Lie.dimension_lt_of_proper_closedSubgroup` gives the strict inequality.

## All component pairs

Choose frames of $H$ and $G$. The frame maps identify $H_l$ with $H_a$
and $G_i$ with $G_b$ over the algebraic closure. By
`Component.derivedDimension_eq_of_localGroupIso` these identifications
preserve derived dimension, reducing the comparison to $H_l$ and $G_i$.
The isomorphism defining the descendant followed by `descendantι` gives a
closed inclusion $H_l\to G_i$. By `GlobalDescendant.inclusion_range_le`
its range centralizes $s$ on every test scheme. This is where the first
conjunct of `RationalComponentRatioStatement` identifies the preimage
with the neutral centralizer upstairs. Finally `CentralQuotient.central_map`
would carry a central $s$ to a central $q_i(s)$, so $s$ is noncentral.
The closed inclusion therefore satisfies the preceding strict bound.
