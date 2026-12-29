# A regular correction for the gamma-scaled block operator

For general linear blocks over a $p$-adic field, use the normalization of
AGIKMS v3 §1.7 and the product comparison in Proposition 2.1.7 and §§2.2–2.4.
We derive an equality on the joint regular locus in all block parameters,
including cancellations at vanishing unshifted reciprocal polynomials.
The scalar at zero may depend on the block order in this generality.

For an inversion $i,j$, put $x=s_i-s_j$. Write $P_{ij}(x)$ and
$D_{ij}(x)$ for the reciprocal polynomials evaluated at $q^{-x}$ for
$\pi_i\times\pi_j^\vee$ and $\pi_i^\vee\times\pi_j$. The numerator and
denominator of the normalizer are $A=\prod P_{ij}(1+x)$ and
$B=\prod P_{ij}(x)\epsilon_{ij}(x)$. Define `dualShift` by
$H=\prod D_{ij}(1-x)$ and `correction` by $A/H$.
`gammaProduct_eq` writes the local coefficient product as $B/H$ by
rearranging factors with the totalized inverse. The tempered pair table and
pair swap give $H(0)\ne0$. Both shifted products are entire, so $A/H$ is
analytic at zero and has value `residual` there.

For presentations $J=J_n/c$ and $R=R_n/d$, the cleared normalization
is $(Ac)R_n=(dB)J_n$. Multiply it by $H^{-1}c^{-1}d^{-1}$. For $c,d\ne0$
this proves $(B/H)J=(A/H)R$ without inverting $B$. Transport into the
common-Levi target gives `balancedDirect_eq`. The joint regular locus is
dense open by the rational presentation theorem. On each positive line
the unnormalized presentation is regular somewhere by convergence and
the normalized one is regular at zero. Their two denominators are thus
nonzero on a sufficiently small deleted neighborhood of zero on the line.
Finally `regularDirect_zero` identifies the value of $(A/H)R$ in the
common-Levi model with the transport of `jacquetValue`.
