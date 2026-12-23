# The original parabolic in compact matching

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148, identifies the Levi of the barred parabolic with the image
of the original connected centralizer in the Levi. The Lie parameter
and matching representatives of §§5.3–5.4 use this subgroup.

`DiagramParabolicMatching` takes the direction $y$ of the barred
parabolic in the fixed torus. It records dominance of its image in
the original torus, centrality and rationality in the quotient,
the pinned cover and folding data of `DiagramParabolicLift`, and
one geometric comparison `DiagramAmbientComparisons` at $y$.

## Preservation of the geometric subgroups

`same_face` proves equality of the geometric dynamic parabolic functors
and equality of the geometric cocharacter centralizer functors for two
cocharacters whose root evaluations agree up to one positive integral
factor. The split pinning identifies the relative roots and their lattice
pairing with the roots and evaluations of the datum. Multiplication by a
positive integer preserves nonnegativity and the zero test in both
directions. The relative-root criteria for parabolic and centralizer
inclusion then give the two equalities on all scheme tests.

`position` applies `DiagramParabolicLift.direction`. Injectivity of the
fixed torus inclusion identifies the original cocharacter in that
construction with $y$. The projected direction gives a Levi position
with the same covering morphism, lattice identification and root index
map. The subgroup equalities allow the geometric comparison to use the
same embedding after projection.

## Specialization to matching

`matching` assumes `DiagramMatchingConstructionStatement` and the
remaining group, row, chamber, coordinate and regularity hypotheses of
that statement. The comparison just obtained supplies comparisons at
every realization of the lower Levi by
`DiagramAmbientComparisons.comparisons`. Applying the construction and
base changing the resulting lower Levi inclusion shows that it
represents the centralizer of $y$ over the separable closure. The
parabolic is also the original one. The comparison and folding data
are inputs to this specialization.
