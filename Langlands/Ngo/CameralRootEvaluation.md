# Evaluation of the root realization in an outer frame

For an evaluation $E$ of a group over the twisted quotient, `Evaluation.chart` records its section in the fixed functor of the algebra of global functions, using a chosen outer frame. The formula `chart_spec` computes its character values at any further lift with that frame. If $E$ realizes the root condition, this map is injective and its image is precisely the subgroup of root points by `FixedChart.mem_rootFamilies_iff_rootPoints`.

To detect equality of two sections it suffices to compare character values on affine lifts compatible with the chosen frame. Indeed, `FixedChart.existsFrame` applied to the spectrum of the cameral cover ring supplies the universal evaluation. Equality of all characters there gives equality of the fixed points by the isomorphism between this ring and the global functions of its spectrum. Injectivity of the chart concludes the argument.

The module also gives two elementary tools for the comparison. Full faithfulness of the affine spectrum functor supplies an algebra presentation of a toral lift with affine source. Two injective group homomorphisms with equal images identify their sources by unique lifting.
