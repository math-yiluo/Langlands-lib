# Removing the profile from transverse residues

`DatumGramContour.HasProfileGapLimits` requires `HasTranslatedGapLimits` for
each smooth compactly supported height profile at one fixed parameter.
At a parameter with distinct entries, `HasProfileGapLimits.tendsto_coefficient`
then gives a transverse limit for each unweighted coefficient after
multiplication by the singleton gap.

The key step is `exists_laplaceWeight_ne_zero`. For either injective height
map, a continuous linear left inverse gives a neighbourhood of zero in
`positivePhaseSet`, the set where the exponential on each preimage has
positive real part. Take a nonnegative real smooth bump equal to one at zero
with compact support in the intersection of the two neighbourhoods. Each
integrand has nonnegative real part everywhere, strictly positive at zero.
Both Laplace integrals are therefore nonzero, including the one for the
conjugated profile since the bump is real.

Apply `HasTranslatedGapLimits.tendsto_weightedResidue` to this bump and
divide by its continuous weight near the parameter. Multiplication by the
weight of any other profile gives `HasProfileGapLimits.weightedResidue_eq`,
including at a zero of that weight. Together with almost-everywhere
distinctness on interval planes and `groupedEntry_transverseResidue_eq`, this
proves `groupedEntry_residue_blockSum`. The residue integral on a shorter
plane has exactly the original translation and Laplace factors, with each
coefficient replaced by its transverse residue. This identity assumes the
profile gap limits almost everywhere on that plane.
