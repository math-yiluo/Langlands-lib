# Boundary estimates for the shift to the imaginary axis

`IsBoundedContourContinuation f M cond σ` collects the scalar data for a vertical contour. The threshold is at least one. The function $M$ is meromorphic on the plane, has the indicated right half-plane pole profile, and agrees with $f$ for $\Re z>σ$. It is holomorphic and bounded along the imaginary axis and is bounded on each vertical line to the right of $σ$, with a line-dependent bound.

This condition is derived to combine the imaginary isometry with the two-block pole and absolute convergence results. `exists_isBoundedContourContinuation` compares the meromorphic germs of the continuations from the imaginary-axis and pole assertions by agreement far to the right. It uses the former continuation, retaining its actual imaginary-axis values. `exists_blockSwapCompactLeviPairingOnLine_boundedContour` applies this to a section of a cuspidal pair with unitary central characters and a cuspidal automorphic target test, assuming the operator pole profile. The source automorphy result supplies the hypothesis of the right boundary estimate.

`IsBoundedContourContinuation.verticalLineIntegral_shift` assumes exponential growth of the cleared numerator on $0\leq\Re z\leq a$ with $a>σ$. For the weight $W$ of the two compactly supported smooth tests and a real target direction it gives

$$
i\int_{\mathbb R} W(a+it)f(a+it)\,dt - i\int_{\mathbb R} W(it)M(it)\,dt
=2\pi i W(1)\,\operatorname{Res}_{z=1}M(z).
$$

The residue is expressed by `rightHalfPlanePoleNumerator M 1`. Along a line avoiding the possible pole, continuity transfers the uniform bound to the meromorphic normal form by approaching each point along the punctured line. Multiplication by $z-1$ gives at most linear growth. Phragmén–Lindelöf now gives the polynomial estimate required by the full-line shift. On either vertical line the normal form agrees with the continued function off a discrete exceptional set, so the weighted integrals agree. The comparison far to the right then gives the original right integral. No interior growth estimate for the intertwining operator is asserted here.
