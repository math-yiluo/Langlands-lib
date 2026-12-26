# A simultaneous splitting field for diagram tori

The finite torus charts for transfer factor descent use one Galois extension inside a chosen separable closure $\Omega/F$. The auxiliary field $E$ can already contain the unramified fields used for the integral models of the pinned tori. The matching tori can require ramification.

`DiagramSplittingStage E T` records a finite Galois intermediate field containing $E$ over which all members of the family $T$ split. For any finite index type and any family of tori, `exists_stage` proves existence. It applies `Cover.CommonSplittingField.exists_intermediateField` to each torus, takes the supremum of the resulting fields and $E$, and extends each splitting along the inclusion. The construction works even for an empty family.

`split_of_le` gives the splittings over every larger intermediate field. `enlarge` forms the compositum with one further finite Galois intermediate field and keeps all the splittings. This is useful when the additional field contains coefficients of geometric Lie vectors. These are consequences of finite Galois splitting and functoriality of base change.
