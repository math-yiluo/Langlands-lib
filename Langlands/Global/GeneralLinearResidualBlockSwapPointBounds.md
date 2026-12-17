# Boundary estimates for a two-block integral at a fixed point

For the block sizes $r+1,t+1$, `blockSwapPointIntegral F r t φ g` is the standard block-swap integral of the transported section at $g$ with parameter $z\lambda_1$. The output point is fixed throughout each estimate. The definition keeps the ordinary integral, including its convention of value zero for nonintegrable integrands.

## The two boundaries

`blockSwapPointIntegral_eq` recovers the ordinary integral from the intertwining operator on the relative line by multiplying by $\exp(zH)$, where $H$ is `blockSwapLineTargetHeight F r t g`. This follows by cancelling the exponential in `blockSwapIntertwiningOperatorOnLine_eq_exp_mul`. On the imaginary axis the Weyl map takes $z\lambda_1$ to an imaginary parameter, so the real part of its pairing with the target height vanishes. Thus `norm_exp_blockSwapLineTargetHeight` gives norm one.

`blockSwapPointIntegral_vertical_bound` bounds the ordinary integral on every vertical line. The height twist contributed by the imaginary part of $z$ has norm one. Applying the integral norm inequality therefore gives the same upper bound for all imaginary parts, the integral of the norm at the real parameter. This argument by itself makes no assertion of absolute convergence.

For a section of a cuspidal pair with unitary central characters, with compact adelic additive quotient, `blockSwapPointIntegral_hasBoundedImaginaryContinuation` uses `exists_blockSwapSchemeSection_twist` and the comparison with the standard parabolic family. The imaginary-twisted square-integrable source satisfies the hypotheses of `hasBoundedImaginaryContinuation_intertwiningOperator`. Multiplication by the entire target exponential preserves agreement with the integral sufficiently far to the right, analyticity along the imaginary axis and its uniform bound there.

## Clearing

`exists_continuousAt_blockSwapPointIntegral` pulls back `intertwiningRegularHolomorphy` in finite-dimensional coordinates along the relative line and multiplies back the exponential. It gives continuity on an initial right half-plane common to all output points.

`blockSwapPointIntegral_hasPairClearing` is a consequence of these estimates, `exists_isBoundedContourContinuation` and `HasPairClearing.of_quotient`. It assumes a meromorphic continuation with the right half-plane pole profile for a proposition `cond`, and a right quotient continuation. The result supplies a function analytic at each point of the closed right half-plane with polynomial growth on each strip there. On a sufficiently far right half-plane it equals the integral times $z-1$ if `cond` holds, and equals the integral itself otherwise.
