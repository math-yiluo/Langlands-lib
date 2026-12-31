# Subgroup acyclicity of the relative Weil splitting module

`GlobalLift.global_trivial` uses only generation and restriction compatibility of the fundamental classes. For $G=\operatorname{Gal}(E/F)$ the representative in `ClassExtension` has ordinary class $c_{E/F}$. By `fundamentalClass_subgroupConditions`, on every subgroup $H$ the first cohomology of the idèle classes vanishes and the restricted class generates a second cohomology group of order $|H|$. Computing the cardinality of the subgroup of multiples gives `Tate.IsTateClass`.

For a normalized cocycle with this property, `splitting_trivial` considers the two rows
$$
 0\to A\to B\to I\to0,\qquad 0\to I\to\mathbb Z[G]\to\mathbb Z\to0
$$
of `CocycleSplittingExtension`. Here $A$ is the coefficient module, $I$ is the augmentation ideal and $B$ is the splitting module. The rows split over the integers. The ordinary class of their double boundary on $1$ is the class of the given cocycle by `scalarDoubleBoundaryClass_eq`.

`res_boundary` commutes restriction with each of the two Tate connecting maps using `restriction_scalarSplit_delta`. Restriction preserves the class of the invariant $1$ in Tate degree zero and agrees in degree two with ordinary restriction by `TateTheorem.restriction_two_apply`. Thus the restricted rows have the restricted class. `IsTateClass.res` and `tateCupIsomorphism` give bijectivity of cup with this class in every degree over $H$. The restricted regular module is acyclic by `regularIsoCoinduced` and `restrictedCoinduced_tate_isZero`. The double-boundary criterion `scalarDoubleBoundary_middle_isZero` gives vanishing in every Tate degree for $B$ restricted to $H$.
