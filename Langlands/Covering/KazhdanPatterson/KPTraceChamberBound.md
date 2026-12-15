# Polynomial bounds on the positive chamber of the KP cover

`TraceRaySpanFinite` asks for finite-dimensional span of the translates of a function by the nonnegative integral powers of one lift.

This module derives a weighted bound from square integrability and finite-dimensional approximations on fundamental rays. It combines the geometric descent of `PositiveChamberDescent` with the normalized convergence in `KPTraceRayMainTerm`.

Write $u_\alpha(a)$ for half the logarithm of the norm of a simple root on the Siegel torus. On the chamber where every $u_\alpha$ is nonnegative set $h=\sum_\alpha u_\alpha$. The lemma `exp_sum_halfLog_le_sqrt_siegelModulus` proves $e^h\le\sqrt\delta$ by squaring and using the positive integral simple-root exponents of the modulus.

For a continuous representative $f$ of a genuine square-integrable quotient vector, `KPTraceCoverData.traceChamberBound` considers all lifts $x$ of $a k$ with $k$ in a fixed compact set. It assumes bounds on $f$ on the parts of bounded $h$. For each root it requires a lifted ray increasing that coordinate by at least one while fixing all others, and a continuous function $g_\alpha$ whose translates by the nonnegative powers of the lift span a finite-dimensional space. The error from the pullback of $f$ must be bounded wherever the corresponding coordinate is maximal, uniformly for each compact right factor. Under these conditions, for each natural number $d$ there is a uniform bound

$$
 |f(qx)| (1+h(a))^d \le B\sqrt{\delta(a)}.
$$

The proof first restricts the error bounds to translates of compact sets along the rays. The normalized translates of each main term then converge to zero at every point by `TraceRayApproximation.decay`. Scalar normalization preserves containment in the translation span, so `hasSampleContraction_of_tendsto` applies. Finally `HasRayDescent.exists_bound_of_exp` propagates the bounds from bounded height through the chamber, using the exponential estimate to control the error.
