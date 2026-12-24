# The real root integral in cotangent coordinates

`Wall.RealKernel.CotangentChart` specifies the geometric and measure data for the split real calculation of the same-Levi integral in AGIKMS, Appendix A.6, p. 151. It uses the right covariance convention of `WeylLift.kernel`. The measurable coordinate from the real line pushes Lebesgue measure to the given quotient measure. The split direction $H$ satisfies $\rho_P(H)=1$. At $x=\cot\theta$ with $0<\theta<\pi$, the coordinate has a representative $n$ in the target radical such that
$$
n^{-1}w=r(\theta-\pi/2)\exp(-\log(\sin\theta) H)m
$$
for some $m$ in the source radical. The rotation $r$ is as in `RealKernel.Rotation`. These are hypotheses on a chart. The calculation does not assume injectivity or a choice of a measurable lift of the representatives.

`height` reads off the split coordinate of this factorization. If $\operatorname{Re}\nu(H)\ge 1$, the scalar weight at this representative is bounded by $\sin^2\theta=(1+x^2)^{-1}$. Every real $x$ has such an angle. Thus `initial` places the strict half-plane $\operatorname{Re}\nu(H)>1$ inside the interior of the region of integrability for a Borel quotient. This uses openness of the strict inequality and integrability of the displayed bound against Lebesgue measure.

`kernel` applies the right covariance of the flat section and the rotation addition law. The exponential of the split coordinate contributes the complex power $(\sin\theta)^{\nu(H)+1}$, since the sine is positive and the inducing shift is $\rho_P$. Evaluation at $k r(t)$ then uses the original section at $k r(\theta+t-\pi/2)$. Given a continuation of the unnormalized integral, `integral` obtains exactly this formula for its scalar evaluation in the strict half-plane by `Continuation.realizes_value`, commuting a continuous linear form with the Bochner integral and pulling the integral back through the measured coordinate.

Separately, `Rotation.HalfTurn` requires that $r(\pi)$ belong to the source zero Levi and its inverse act on the inducing representation by $(-1)^e$. Its `parity` lemma applies right covariance to prove the angular parity condition of `RealKernel.Orbit`. All these steps are internal deductions from the stated chart or sign data.
