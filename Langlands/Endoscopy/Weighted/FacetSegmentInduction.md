# Induction along one segment by strict grid crossings

The subdivision in `FacetFixerSteps` yields a chain of `NoCrossing` steps.
For lattice and fixer indices one also needs to retain the direction and
the order of the intermediate points on the original segment.
`NoCrossing.segment_induction` supplies this form of subdivision.

Count triples consisting of two coordinate labels and a grid value
strictly between their shift differences at the endpoints, in increasing
order. The labels include the toral part, of weight zero. Finiteness
follows from the bounded grid interval lemma `OnGrid.finite_Icc`.
A failure of `NoCrossing` gives such a triple by subtracting the two
grid values. Rational interpolation at this level gives an interior cut.
On either subsegment every counted crossing was counted on the original
segment, and the chosen one drops out since it is now at an endpoint.
Strong induction on the count proves the principle.

`Iwahori.split_openSegment` uses the barycentric coefficients to keep
track of a position preceding the start of the segment after a cut.
