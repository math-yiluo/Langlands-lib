# Quadratic stationary phase after dilation

`Langlands.Analysis.QuadraticStationaryPhaseStatement` states the leading
term of stationary phase for a real nondegenerate quadratic form. Let $B$
be a symmetric nondegenerate bilinear form on a finite-dimensional real normed
space $E$ with additive Haar measure $\mu$. There is a nonzero complex
constant $c$, independent of the smooth compactly supported complex amplitude
$a$, such that
$$
 \lim_{s\downarrow 0}\int_E e^{i B(x,x)} a(sx)\,d\mu(x)=c\,a(0).
$$
The form may be indefinite. For each positive $s$ the amplitude still has
compact support. No integral of the bare oscillatory factor is required.

This internal analytic formulation is motivated by applying the substitution
$y=sx$ to the quadratic phase $B(y,y)/s^2$ with amplitude $a(y)$ and
normalization $s^{-\dim E}$. It isolates the part of an identity limit that
can be obtained from ordinary Gaussian Fourier integrals. In diagonal
coordinates the corresponding regularized phases are products of the
one-dimensional complex Gaussians of `fourierIntegral_gaussian`, with
positive real damping tending to zero. This module states the limit and
does not compute the constant or prove convergence.
