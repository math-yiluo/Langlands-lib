# Spherical moments determined on lifted support

`IsKPSupportedReplacement` combines a tame model and left invariance of the initial factor at the lifted level with a spherical replacement. The actual multiplier of that replacement must agree with the prescribed scalar whenever the summand has `HasKPLiftedSupport` at the coordinate.

`HasKPSectorWeights.supported` treats any finite set of these substitutions. It proves that multiplying the original weights by the products of the **prescribed** scalars gives sector weights for the changed factors. Choose actual multipliers from the replacements and use `HasKPSectorWeights.finite`. On each summand with nonzero original weight, the local measure and topological hypotheses from the replacement allow `HasKPSectorWeights.liftedSupport` to be applied. Hence each factor in the product agrees with the prescribed one. When the original weight is zero both weighted products vanish.

`HasKPSectorWeights.supportedMoment` uses uniqueness of sector weights to identify the sum of these weighted products with a given sum for the changed tests. Its application to normalized tame Hecke words uses `KPTraceCoverData.tameWord_supported`, obtained from `tameModel` and `tameWord_replacement`. This allows the ambient parameter to be used throughout the sum even though its values outside lifted support need no character interpretation.
