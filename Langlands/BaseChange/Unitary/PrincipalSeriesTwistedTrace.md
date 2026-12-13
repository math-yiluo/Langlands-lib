# Twisted elementary traces from ordinary Weyl labels

This module derives two twisted elementary trace formulas for a cyclic action on Borel data equipped with a norm comparison. The formulas implement the fixed-weight and fixed-label calculations in J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), pp. 526–527, Proposition 7′. They use the twisted version of the elementary trace calculation of Proposition 4, pp. 522–523.

The torus is assumed commutative and the cyclic action continuous. At each regular point with regular norm, the trace calculation uses a twisted elementary level stable under the action, with stable opposite subgroup. The upper elementary density times the upper half-modulus is assumed to equal the base elementary factor at the norm.

## Passing to the Jacquet module

`Intertwiner.jacquetAction` transports the action on the ordinary coinvariants through `Jacquet.Localization.trivialEquiv`. It sends the class of a vector to the class of its image under the intertwiner. The elementary test agrees with the general twisted test because the level has Haar volume one and the torus is commutative. For an admissible representation with ordinary Weyl-labelled Jacquet factors, `twistedDistribution_eq_trace_jacquetAction` applies `Jacquet.twistedElementaryTraceStatement` and then `trace_twistedElementaryJacquetAction_eq`. The latter uses triviality of the compact torus action to compute the trace on the whole Jacquet module.

## Two trace expansions

* `NormComparison.hasTwistedTraceWeights_of_hasWeylWeights` assumes invariance of the half-modulus. The ordinary labels for the pullback character give finite dimensionality, and `trace_rho_mul_eq_sum_fixedJacquetCharacters` from `PrincipalSeriesJacquetWeights` expands the trace by fixed generalized characters. Each coefficient is the trace of the descended operator on that weight space.
* `NormComparison.hasFixedWeylTrace_of_grading` uses `HasPermutedJacquetGrading.exists_trace` from `PrincipalSeriesPermutedTrace`. Each fixed label contributes its normalized Weyl character once after extracting the common half-modulus. Equivariance of the norm identifies that character with the corresponding base Weyl character evaluated at the norm. `NormComparison.sum_fixed_eq` reindexes the sum by the subtype of fixed labels. The ordinary labels needed for the compact torus argument may differ from the labels of the permuted grading.

Both formulas finish by combining the common half-modulus with the elementary density.
