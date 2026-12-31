# Realization of the common Iwahori–Weyl group

`IwahoriWeylLiftStatement` compares the rational normalizer with the
permutation group of `FacetIwahoriHecke`. The permutation convention
remembers the motion of the enlarged apartment, including heights on
rational characters, and fixes the complement of the positions.

The proof of `iwahoriWeylLift` applies
[`iwahoriWeylLift_of_anisotropicChartBounds`](FacetIwahoriLiftReduction.md).
Its input is invariance of the geometric Lie bounds when every root is
minimal. To prove this, combine the descended chart coordinates of
[`facetChevalleyDescent`](FacetChevalleyDescentProof.md) with the split
lattice description of
[`kpSplitChevalleyLattices`](FacetChevalleyLieCoordinatesProof.md).
`facetTameSplitFullLattice_of_chevalley` gives the full comparison over a
splitting field. The Galois transport theorem `kpLieGaloisTransport` and
`facetTameSplitPoint_of_fullLattice` give the fixed building point.
`facetTameSplitLattice_of_fieldPoint` applies this result over the field
supplied by `facetTameSplitField`. Finally
[`anisotropicChartBounds_of_tameSplit`](FacetAnisotropicChartBoundsReduction.md)
uses tame descent and the fact that the reduced building of the
anisotropic chart modulo its center has a single point.

In the lift reduction, choose the maximal split torus supplied by
specialness. The linear comparison
`Chart.linearWeyl_factors` gives lifts of the linear Weyl motions about the
special point and identifies the action of each normalizer element fixing it.

For the translations use the chart of the centralizer constructed by
`Chart.Realizes.exists_minimalChart`. Its restricted transport has the same
translations as the ambient transport. Every one of its roots is minimal,
so the anisotropic bound theorem applies. The theorem
[`chartHeightImage`](FacetChartHeightImageProof.md) identifies
the allowed directions with the heights of its rational points. Together
with the subsystem bound comparison, `Chart.Restricts.translation_lifts`
then gives both directions of the translation comparison. The rational
range of the chart embedding is precisely the centralizer of the rational
split torus.

Finally `Chart.lifts_of_factors` composes the lifts of generators, and in
the reverse direction factors each normalizer element into a special fixer
and a centralizer element. Uniqueness follows from detection of invariant
displacements by the geometric split bounds and the rational character
heights, as proved in `FacetIwahoriMotion`.
