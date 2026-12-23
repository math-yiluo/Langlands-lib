# Restriction of common Lie grades to subgroup charts

This is a consequence of the common facet construction in `FacetTameCommon` and
the zero extension of grades in `FacetGradeRestriction`. The motivation is
the use of the same torus coordinates in different reductive groups in
Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*,
§§1–3. In a Levi or centralizer application one may already have chosen both
subgroup charts. The comparison below keeps those choices.

The compatible inclusions use `Chart.Restricts.subsystem` and
`Chart.Restricts.onOrbit` from [FacetInclusion](FacetInclusion.md).

`TameCommonFacets.Restricts` records restriction of the transport and both
coordinate systems at the same grid denominator. `TameCommonFacets.restrict`
constructs such a model under the descent, subsystem transport, subsystem
lattice and `TameCommonModelStatement` hypotheses and the same prime and rank bounds.
Uniqueness identifies the two restricted transports. The ambient word vectors
and grid restrict along the given inclusions. Descent supplies finite grades
at every fixed position of the subgroup charts. The full compact reductions
require tame values on the subgroup roots.

At every ambient fixed position and rational depth,
`TameCommonFacets.Restricts.compare_iff` says that two subgroup lattice
representatives have corresponding quotient classes exactly when their images
have corresponding ambient classes. Indeed both comparisons amount to equality
of reductions, and passing to the ambient lattices applies the same injective
zero extension to both reductions.
