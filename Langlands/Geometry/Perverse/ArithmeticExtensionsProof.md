# Extensions via exact Weil realization

`Langlands.Geometry.Perverse.arithmeticExtensions` proves
`ArithmeticExtensionsStatement`.

To obtain `weilRealization_triangulated`, compose realization with
the inclusion of Weil complexes into the derived category of Weil
sheaves and the derived equivalence with condensed coefficients.
The composite of the inclusion and equivalence is fully faithful
and triangulated. The comparison `finiteBaseNativeDescentComparison`
identifies the longer composite with the constructible inclusion
followed by the functor on derived categories induced by exact
geometric fibre descent.

The lemma `triangulatedOfComparison` applies `Functor.CommShift.ofComp`
to lift the coherent shift isomorphisms through the fully faithful
functor. The comparison respects these shifts by construction.
`Functor.isTriangulated_iff_comp_right` then reflects the triangulated
structure back to realization.

For the upper bound apply realization to the distinguished triangle
and use `WeilComplex.IsMixedOfWeightsAtMost.of_distTriang`, which uses
exactness of the ordinary cohomology sequence. For the lower bound
take the opposite of the realized triangle and apply Verdier duality
with its triangulated structure. The outside terms occur in reverse
order, each with upper bound $-w$. In both cases zero objects map
to zero objects and isomorphisms preserve the upper bound. Finally
`ExtensionStable.inf` combines the two conclusions to give purity.
