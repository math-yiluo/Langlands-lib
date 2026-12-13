# A pointwise estimate from radial derivatives

On a ball of a finite-dimensional real normed space, suppose
\(\|\frac{d^k}{dt^k}u(ty)\|\le M_k(ty)\) for \(0\le t\le 1\), where each
\(M_k\) is measurable. The estimate `measure_ball_mul_enorm_le_radialTaylor`
bounds the norm of \(u(0)\) times the Haar measure of the ball by a weighted
sum of integrals of the \(M_k\) over that ball.

The proof applies Taylor's formula to each ray from time \(1\) to time \(0\),
then integrates over the starting point \(y\). Interchanging the remainder
integrals leaves the dilation \(y\mapsto(1-t)y\). The weight
\((1-t)^n\) in the remainder compensates for its Haar measure factor when
\(n\) is at least the dimension. The coefficients in `radialTaylorWeight`
come from the one-variable Taylor bound on the ball of radius \(2\).
