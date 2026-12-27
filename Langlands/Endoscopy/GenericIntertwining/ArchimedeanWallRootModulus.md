# The two half-sums on a split rank-one diagonal

`Wall.RootMap.Measured` asks that one additive measure on the root field give both quotient measures by the coordinates of `RootMap`. For the split calculation of AGIKMS, Appendix A.6, p. 151, `RootMap.rho` uses just the backward pushforward of an additive Haar measure, the backward Weyl measure law and finiteness on compact sets. It also uses a common refinement whose inner split part lies on the line of the diagonal $H$. It proves

$$
\rho_P(H)=\rho_Q(-\mathrm{split}^{-1}H)=\dim_{\mathbb R} F.
$$

The argument applies to the `RCLike` root field. It adapts the dilation calculation for a whole rank-one radical in `ArchimedeanSplitModulus` to the quotient by the common radical.

Conjugation by the diagonal at parameter 1 sends the upper unipotent with coordinate $-x$ to the one with coordinate $-e^2x$. `RootMap.difference` calculates the effect on the measure in two ways. Pushing the additive Haar measure through this dilation gives $e^{-2d}$ times the original measure, for $d=\dim_{\mathbb R} F$. The quotient measure law gives the multiplier $\exp(\rho_Q(\mathrm{split}^{-1}H)-\rho_P(H))$. The image of the closed unit ball is compact, and its preimage contains the open unit ball. Thus its mass is finite and positive, so evaluation there permits cancellation of the measure. Injectivity of the exponential identifies the exponents.

`Refines.rho_of_difference` decomposes $\mathrm{split}^{-1}H$ into inner and outer split coordinates. By the refinement formula for the difference of the half-sums, the inner component $X$ has $\rho_T(X)=-d$. By the line hypothesis it maps to $rH$ on the source side. The inner half-sums are opposite, giving $r\rho_P(H)=d$ and $r\rho_Q(\mathrm{split}^{-1}H)=-d$. Positivity of $d$ forces $r\ne0$, so the sum vanishes. Together with the difference this gives both stated evaluations.
