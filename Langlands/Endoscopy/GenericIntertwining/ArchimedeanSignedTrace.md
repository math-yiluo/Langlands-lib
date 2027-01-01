# Graded traces in both orientations of a complex wall

For a relative grading $D$ and a classical Levi $C$, `signedLines` takes all
absolute lines, of either sign, whose restriction to $C$ lies in the fibre of
an oriented root direction $\delta$. This indexing lets one use the diagonal
parameter in every chamber while retaining the choice of positive weights
used to define the spectrum.

`RelativeGrading.complex_expansion_signed` gives a `Position.Expansion` at
scale one and shift zero for the standard complex spectrum on any root
direction. It assumes a standard coarse Levi, initial weights exactly
`positiveWeights C`, compatible split twists, and a bounded coarse parameter
with a diagonal refinement on a Levi with full split center. Degrees must
agree at opposite weights. The indexing set must map bijectively onto
`signedLines C δ`, and each position must read the corresponding diagonal
root character with the degree of its restriction. The theorem takes the
additive character parameter and positive measure scale as inputs.

The argument derives the expansion from the graded trace in
`ArchimedeanGradedTrace`. For an initially positive direction, disjointness of
the initial weights and their negatives forces each contributing absolute
line to be positive. Grouping the sum by restriction then recovers the
diagonal trace. For the opposite direction, dualizing every complex block
evaluates the trace at the inverse Weil element. The diagonal root character
there is the original character for the negative line. Negation bijects the
two fibres and preserves the grading. In either orientation the indexing
bijection rewrites the trace as a sum over positions, so
`Position.expansion_of_complexTrace` applies.
