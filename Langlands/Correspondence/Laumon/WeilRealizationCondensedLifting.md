# Full faithfulness and the condensed model of Weil realization

`Langlands.Henniart.Laumon.weilRealizationFullyFaithfulOfCondensed`
transfers full faithfulness from condensed geometric-fibre descent to
`weilRealization`. Let \(A\) denote the inclusion of arithmetic bounded
constructible complexes into the derived category of condensed modules.
Let \(J\) be the derived functor of `geometricFiberWeilLowerStar`, with
values in the derived category of condensed Frobenius pairs. The input
is a fully faithful structure on \(J\circ A\), so the Hom
comparison is required on the arithmetic bounded constructible objects.

The natural isomorphism `WeilComplex.finiteBaseNativeDescentComparison`
identifies \(J\circ A\) with Weil realization followed by the
native constructible inclusion and the derived coefficient equivalence.
The last two functors form a faithful composite. Transporting the input
along the natural isomorphism and applying
`Functor.FullyFaithful.ofCompFaithful` gives the preimage of a native
Weil morphism. This preserves the map and preimage equalities of full
faithfulness.

The comparison uses `finiteBaseNativeDescentComparison` from
weil-conjectures at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
