# Smooth induction along an open quotient

For a continuous open surjection of topological groups `π : L → G`, a smooth induced function on `G` pulls back to a smooth induced function on `L` for the preimage of the inducing subgroup and the pulled-back coefficient action. The converse follows because the coefficient action is trivial on the kernel of `π`, so covariance makes the value at any lift of a point in `G` independent of the lift. The image of an open right stabilizer in `L` is an open right stabilizer of the descended function.

`smoothQuotientInductionEquiv` packages these inverse operations as an equivalence for right translation by `L`. This follows directly from the covariant-function model of smooth induction and applies to central-product presentations even when the quotient map has no homomorphic section.
