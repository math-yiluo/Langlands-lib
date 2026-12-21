# Comparing quotient classes in a fixed pair of subgroup charts

This is a consequence of the common facet construction in `FacetCommon` and
the zero extension of grades in `FacetGradeRestriction`. The motivation is
the use of the same torus coordinates in different reductive groups in
Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*,
§§1–3. In a Levi or centralizer application one may already have chosen both
subgroup charts. The comparison below keeps those choices.

For a compatible inclusion `Chart.Restricts`, `subsystem` gives the ambient
`Chart.Subsystem` criterion. The torus point lifts come from chart compatibility.
For the differential, expand a preimage in subgroup coordinates. Uniqueness
of ambient expansion forces zero entries off the retained roots. Conversely,
restrict a tuple supported on the retained roots and expand it in the subgroup.
Zero extension recovers the original tuple. The lemma `onOrbit` pushes a
geometric conjugator forward through the inclusion. This works because the
differential respects the adjoint action, commutes with scalar extension and
preserves toral vectors in the two charts.

`CommonFacets.Restricts` records restriction of the transport and both
coordinate systems at the same grid denominator. `CommonFacets.restrict`
constructs such a model under the descent, subsystem transport, subsystem
lattice and common model statements and the same prime and rank bounds.
Uniqueness identifies the two restricted transports. The ambient word vectors
and grid restrict along the given inclusions, and descent and the common model
statement supply finite grades and compact reductions for the subgroup charts.

At every ambient fixed position and rational depth,
`CommonFacets.Restricts.compare_iff` says that two subgroup lattice
representatives have corresponding quotient classes exactly when their images
have corresponding ambient classes. Indeed both comparisons amount to equality
of reductions, and passing to the ambient lattices applies the same injective
zero extension to both reductions.
