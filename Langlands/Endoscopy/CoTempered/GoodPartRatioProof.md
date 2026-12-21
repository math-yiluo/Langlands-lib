# Proof of the quotient comparison

`goodPartRatio` uses `GoodPart.part` in the expansion of the inducing parameter to obtain the decomposition into the bad half, the smaller parameter and the dual half. In particular every smaller block occurs at the original key. The two Weil coordinates agree on the ground group after changing variables by the inverse of the original coordinate. `BlockTraceCatalog` therefore transfers the compatibility of the block representatives to the smaller key.

Evaluating both inducing trace identities at the norm diagonal supplies the inputs to `blockParameter`. This computes the first difference. `segmentParameter` computes the second from the standard presentations. They have the same right hand side.

`ratio_transfer` applies `virtualGamma` with the common tensor factor, trace character and Haar measure, at zero. To identify the quotient after the update, `ratio_update` checks both cases of the quadratic lift. In each case the conjugated GL representation is unchanged. The degree-zero clause follows from the same application of `virtualGamma`.
