# The shifted coarse stages of a refined intertwining integral

`refinementSourceStages` uses `coarseShiftedInducedEquiv` to shift each
inner induction by its outer exponent. It writes the resulting outer
induction in the zero-parameter model by inserting the outer zero twists.
In `refinementSourceEquiv_eq_coarseStages`, those twists cancel when
`coarseStagesEquiv` flattens the section.

`refinementTargetEquiv_heq_coarseStages` applies the same argument to the
permuted data and uses `refinementTargetEquiv_eq_inducedCast` to identify
the target flat models. `exists_intertwiningIntegral_coarseStages` applies
`exists_intertwiningIntegral_of_refinement` and these two identifications.
It gives the convergent coarse integral and compares each of its values
with the fine integral through the two flattening maps.
