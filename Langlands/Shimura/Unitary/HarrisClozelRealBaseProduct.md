# Detecting local products of CM tests

`RealBaseFactor.DetectsProduct` requires a detecting Schwartz–Bruhat test that evaluates at every local point as the product of the CM functions in the coordinates `divisionRealBaseFactors` above the given place. Values at CM places outside this fibre do not enter the product.

For an irreducible admissible representation in a chart of one CM factor occurring in the regrouped action, `RealBaseAction.exists_nonsplitFactor` chooses a factor and an intertwiner at a nonsplit place. Any test with nonzero twisted distribution for that intertwiner gives detection when its pullback is the component at the unique CM place. At a split place `RealBaseAction.splitFactor` uses the external square with exchange. By `splitFactor_detectsProduct`, a nonzero twisted distribution on the tensor of two tests implies detection of `splitDivisionFunctions` for those tests.

## Origin and proof

These are applications of `RealBaseAction.nonsplit` and `RealBaseAction.split` to the coordinate charts used for finite matching. In the first case, precompose the representation with the chosen CM chart before extracting the intertwiner. In both cases apply `RealBaseFactor.detects_ofChart` to the combined coordinates. The product identities follow from `finiteDivisionProduct_nonsplit` and `finiteDivisionProduct_split`. In the split case `splitDivisionFunctions_apply` places the second component in the coordinates given by the involution, exactly as in `divisionRealBaseSplitChart`.
