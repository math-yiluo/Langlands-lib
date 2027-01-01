# Counted trace comparison using grouped support

`GroupedTraceStatement` combines two comparisons on a single spectral
expansion. One counts occurrences in the discrete space at each simple
site. The other sums their traces on matching tests, with the level
corrections from the same expansion. The intended applications are Arthur,
*The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, pp. 34–35, Theorem 2.5.2
and (2.5.1)–(2.5.8). The criterion by grouped components is derived from
the Library's spectral and local comparisons.

## Spectral inputs and conclusions

The comparison data and spectral formula must satisfy induction and
separation. The conclusion includes `U.Conclusion`. Given a comparison,
parameter data, an automorphic model and `HeckeSpectralLabels.Data`, with
the compactness instance on the parameter field's adelic quotient, one
obtains an expansion satisfying `AtParameters`, the single family identity
and the parameter slice result. For specified simple sites, ranks and
spectra, assume the lower rank condition, frames, local models and
principal places. `GroupedAtSites` then gives decompositions, agreement
of the two displays on the inside spaces, and existence of principal
matches at all simple sites.

## Counting inputs

Choose principal matches, targets with sources, and local packet families.
The comparison uses finite `SiteProbes` for absent labels, `StableFactors`
for their proper rows, and `LowerInducing` for the actual selected Levi
terms. `GroupedInputs` requires a presented family, level coverage, local
involutions and compactness. On the admissible range it requires `StableAt`
for compatible measures and on the proper range `LiftedAt`. On the absent
range it requires the exponent condition and the weight formula for active
data. Emptiness of the packet index type there is part of the presentation.
Vanishing is tested on grouped contributions, so cancellation within a
component is allowed.

## Simultaneous conclusion

Each site has stable support. One family of actions gives `CountedConclusion`
at all sites and `ParameterTrace` on the original coefficient slices. This
includes matching, assembly on the original display, the specified counts
on admissible labels and bottom inside spaces on all other labels. For each
test and matching family the corrected sum holds at every sufficiently
large level simultaneously for all parameters. The construction of the
spectral inputs, the arithmetic and local data, and the vanishing tests
remain hypotheses of this comparison.
