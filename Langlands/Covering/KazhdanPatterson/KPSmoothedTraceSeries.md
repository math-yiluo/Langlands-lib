# Convergence of smoothed spectral trace integrals

For Hilbert spaces $H_i$ fixed within each label, `KPTraceSummable` collects
the three trace estimates used for the empty word in the continuous series
of `KPLinearBlockTwist` and `KPCoverTwistSeries`. The operators are trace
class almost everywhere, their traces are integrable in each parameter
space, and the integrals of absolute traces are summable over the labels.

`KPTraceSummable.of_product` considers $B_i(x)D_i(x)S_i$ on $H_i$ with $x$
in a finite dimensional real normed space $E_i$ with additive Haar measure
$\mu_i$. Assume $S_i$ is trace class with trace pairing bound $c_i$, as in
`TracePairingBound`. Suppose the matrix coefficients of $B_i$ and the vector
orbits of $D_i$ are almost everywhere strongly measurable. Assume also

$$
 \|B_i(x)\|\le b_i(1+\|x\|)^{p_i},\qquad
 \|D_i(x)\|\le d_i(1+\|x\|)^{-q_i}
$$

almost everywhere, with $s_i=q_i-p_i>\dim E_i$. Then the three estimates
follow provided that the nonnegative numbers

$$
 b_i d_i c_i\int_{E_i}(1+\|x\|)^{-s_i}\,d\mu_i(x)
$$

are summable. The integral in this hypothesis retains the normalization of
the individual Haar measures.

The proof approximates each input vector field $D_i(x)z$ by simple functions.
For a simple input the matrix coefficient is a finite sum over measurable
fibres. Taking the almost everywhere limit proves measurability of the
matrix coefficients of $B_iD_i$. Submultiplicativity combines the two power
bounds. The more general `of_smoothing` uses measurability of the trace
pairing, its norm estimate and integrability of a negative power above the
dimension. Integral comparison then gives summability over the labels.
