# From algebraic sections to the outside fixed space

`projectedLeviTraceTerm` inserts the projection onto the fixed vectors for
a subgroup containing every lifted level outside the exceptional set. It
assumes the composite of a bounded map and a trace-class test takes values
in the closed span of `inducingVectors`. These are images of algebraic
sections with finite orbit under the subgroup. Evaluation must intertwine
the parabolic action at each good place with normalized induction from a
genuine discrete summand of a proper standard Levi. A section in this
spanning set need not be fixed by the subgroup.

`KPSectionRealization.project` takes the finite orbit mean in the algebraic
representation. Its realization is fixed. Composing realization with
`fixedProjection` is constant on the orbit by `fixedProjection_act`, so
`BushnellKutzko.TypeHeckeJacquet.map_orbitMean_of_forall_eq` identifies the
realization of the mean with the Hilbert projection of the original image.
The covariance law gives the left transformation rule for each section
slice since its translating element centralizes the local factor. The
subgroup condition gives right invariance of the mean at every good place.

Thus the projection sends each generator to `sectionVectors`. Continuity
of the projection extends this containment to closed spans. Applying
`AdelicUnitaryAction.leviTraceTerm` to the composite of the projection with
the bounded map proves the asserted description of the word trace.
