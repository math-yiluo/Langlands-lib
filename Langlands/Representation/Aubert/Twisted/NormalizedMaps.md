# Naturality of the first inclusions for normalized induction

This module derives the map formulas for the two models in `NormalizedSupports`,
motivated by AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Proposition B.3.2(2b).

Suppose $A,A'$ are full Levi representations, $B,B'$ model the respective first
summands on restriction, and $a:A\to A'$, $b:B\to B'$ commute with the inclusions
of these summands. The functor `ind₀Functor` uses the intersection inside the
full Levi as its source, changing coordinates by `leviIntersection` before
connected induction. `inducedPair_inc` proves that the normalized induced maps
`indMap a` and `ind₀Map b` commute with the first inclusions into the full
inductions. To see this, `inducedPair_eval` identifies evaluation on the open
subgroup with pointwise inclusion of the coefficient. It reduces the change of
inducing representation to the reflexive equality and uses `CoefficientPair.inclusion_eval`.
After evaluation, the desired equality is exactly the assumed equality for $a,b$.
Restriction to the open subgroup is injective in this case by `stableModel`.

If the Levi is contained in the open subgroup, `inducedInside_inc` compares
`indMap a` with `indFirstMap` on the same map in connected coordinates. After
transport of the normalization, the inclusion evaluates to the original function
on the subgroup and to zero outside. Postcomposition by $a$ respects both formulas.
