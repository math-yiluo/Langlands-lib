# Proper Levi parameters from cyclic coefficients

`KPTraceCoverData.HasCyclicLeviLine` is a criterion on the automorphic quotient associated to `LeviQuotientData`. It requires an irreducible closed genuine summand whose localized inductions realize the given spherical data at almost all finite places. One nonzero vector in the summand must satisfy `HasFiniteBlockCoefficients` on the individual determinant-power subgroups.

`KPLeviParameter.of_cyclicLeviLine` gives the genuine proper Levi parameter under this criterion for more than one block, Mezo's Assumption 1, compactness of the additive adelic quotient, and the indicated bicontinuous identifications of finite completions.

The quotient product in `LeviQuotientData` preserves measure. Its pullback therefore gives a linear isometry in L², so the selected vector has nonzero image. `blockQuotientL2Action_pullback` and `leviQuotientProduct_translate` identify the power subgroup actions. Applying `globalBlockMap_of_finiteCoefficients` yields the block summands and multilinear map. Together with localized induction these give the parameter by `KPLeviParameter.of_adelicInduction`.

This criterion is derived internally from the automorphic quotient construction and the cyclic coefficient argument. It does not assert that arbitrary summands satisfy the finiteness condition.
