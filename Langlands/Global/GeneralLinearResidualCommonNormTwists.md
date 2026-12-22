# One cuspidal class up to determinant norm twists

`HasCommonNormTwists F n V` means that there is a single cuspidal realization
$T$ of positive rank, trivial on the split centre, such that for each index $i$
the class of $V_i$ equals the class of $T\otimes |\det|^{z_i}$ for some
$z_i\in\mathbb C$. The equality includes the rank. The definition imposes no
spacing condition on the exponents.

`residual_inducing_common_norm_twists` proves this property for the inducing
data of a finite induced constituent realized in a noncuspidal irreducible
summand of the canonical $L^2$ space for $\mathrm{GL}_{a+1}$ with trivial
split central character. It assumes the specified cuspidal spectral
presentations have irreducible admissible components.

The proof is a consequence of `speh_or_equalRankPacketSupport` and
`HasDatumPacketEvaluation.common`. In the Speh case, each inducing class
belongs to the multiset of twists of the given cuspidal realization.
Membership gives the corresponding index and hence an exponent. In the
packet case, the evaluation forces equality of the untwisted positive-rank
classes. Choose the first block as representative, using the lower bound
of three on the number of blocks. The evaluation supplies triviality on
the split centre. Twisting preserves equality of classes, so the matching
of inducing blocks with packet indices gives the desired twists of this
representative. This argument retains the complex exponent at each matched
index and does not identify the multiset of exponents with a centred interval.
