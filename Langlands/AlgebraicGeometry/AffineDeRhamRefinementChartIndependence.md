# Degree-two refinement: composition, chart independence and Chern uniqueness

Let \(X\) be smooth and separated over \(\operatorname{Spec}R\), with finite
affine open covers. `refinementH2` is the refinement map on explicit
degree-two de Rham classes for a chart assignment from a refining cover to the
original cover.

- `exteriorCechH2Pullback_id` and `refinementH2_id`: the pullback along the
  identity with the identity chart assignment is the identity. The bicomplex
  pullback is then the identity (`exteriorCechBicomplexPullback_eq_id`), and so
  are the induced map on total complexes and on cohomology.
- `refinementH2_comp`: refinements compose with the composite chart
  assignment. Both refinements are pullbacks along the identity
  (`refinementH2_eq_pullback`), and these pullbacks compose
  (`exteriorCechH2Pullback_comp`).
- `refinementH2_congr`: refinement depends only on the chart assignment.
- `interAffineCover`: the chart-by-chart intersection of two affine covers,
  which is again an affine cover because intersections of affine opens of a
  separated scheme are affine.

Now assume the relative differentials have a finite global frame.

- `refinementH2_chart_independent`: refinement does not depend on the chart
  assignment. Let \(T\) be the self-intersection cover of the original cover
  \(U\), with the diagonal assignment \(\delta\) from \(U\) to \(T\) and the
  two projection assignments from \(T\) to \(U\). Refining along a projection
  and then along \(\delta\) is refinement along the identity, which is the
  identity. Since refinement along \(\delta\) is bijective
  (`refinementH2_bijective`), the two projection refinements agree. Two chart
  assignments \(\beta_1,\beta_2\) from \(V\) to \(U\) both factor through
  \(T\) via \((\beta_1,\beta_2)\), followed by the two projections.
- `eq_of_refinementH2_eq_firstChernClass`: let two degree-two classes on a
  cover \(W\) refine, on trivializing refinements \(V_1\) and \(V_2\), to the
  first Chern class of the same line bundle. Then the two classes are equal.
  On the intersection cover of \(V_1\) and \(V_2\), both refinements become
  the first Chern class computed with the same frames
  (`refinementH2_firstChernClass`). By chart independence they are the
  refinements of the two classes along one chart assignment, and that
  refinement is injective.

`RefinesToFirstChern` says that a degree-two class on a cover refines, on some
finite trivializing refinement, to the first Chern class of a given line
bundle. Assume a finite global frame. `RefinesToFirstChern.unique` restates
the uniqueness above in these terms. `RefinesToFirstChern.refine` shows that
refining such a class to a finer cover keeps the property: on the intersection
of the new cover with the old trivializing refinement, chart independence
identifies both refinements, and refinement carries first Chern classes to
first Chern classes.
