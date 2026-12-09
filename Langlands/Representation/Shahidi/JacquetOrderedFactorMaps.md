# Factor maps in ordered Jacquet evaluations

Let `F` be a p-adic field and `T : F.TopologicalData` the supplied topological datum. The ordered refinement of a block parabolic gives a bundled induced representation for each outer block, with smoothness and normalization from `T`. When a specified factor is equivalent to that inner product, `orderedNestedToFlatWithFactors` applies the equivalences to the block values before mapping the nested induction into the flat ordered product.

`orderedInnerShapeEquiv` transports the bundled inner induction across equality of the shapes and the inducing families. `orderedInnerShapeEquiv_symm_functional_eval` transports the product of linear forms by the same equalities. Its proof eliminates the shape and family equalities and then checks evaluation at the given group element. `orderedInnerEquiv_symm_functional_eval` composes that identity with an equivalence to the specified factor.

`orderedActualFactorForms` evaluates each inner section at its entry of the outer Levi and pulls the resulting form back to the specified factor. `orderedNestedToFlatWithFactors_productFunctional_eval` expresses the flat scalar evaluation as the outer half modulus times the product of these forms applied to the outer section. It uses `orderedNestedToFlat_productFunctional_eval` and functoriality of the product form under a tensor map. `orderedNestedToFlatWithFactors_eval_of_pullback` gives the specialization when the outer half modulus is one and the pulled-back forms have been identified.

The identities implement the algebraic evaluation in induction in stages used in Shahidi, *On Certain L-Functions*, American Journal of Mathematics 103 (1981), printed pp. 338–340.
