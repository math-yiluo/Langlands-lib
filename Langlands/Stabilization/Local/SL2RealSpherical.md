# The two real spherical normalizations

Use the split torus of real $\mathrm{SL}_2$, coroot of length one and
even inducing character $|u|^z$. The scalar calculation in
`SL2Real.SphericalStatement` starts with the spherical eigenvalue
$$
  r(z)=\Gamma_{\mathbb R}(z)/\Gamma_{\mathbb R}(z+1).
$$
Here are the coordinates motivating this input. A bi-rotation-invariant
test acts through the fixed line in the compact picture. A constant
section is possible for the even character. The odd character has no
such section since $-1$ is a rotation. In the opposite intertwining
integral the normalized spherical section contributes
$(1+x^2)^{-(z+1)/2}$ on the unipotent coordinate. For $\Re z>0$
the beta integral is $\sqrt{\pi}\Gamma(z/2)/\Gamma((z+1)/2)=r(z)$.
This explains the scalar used in `ratio`. The representation and beta
integral identifications are background for the model.

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.1–5.4, the even root has $N=0$. Both `realRootFactor 0`
and `realRootRho 0` equal $r$. Consequently the full and partial
normalizations of the spherical eigenvalue are one away from the
nonpositive integers, with the continuation `normalized` identically
one. For the ordinary family, cancellation of the factors at $z$ in
the half-shift formula of IX.5.4 (2) gives the lower member
$$
 B(z,s)=r(-z)r(z+s/2)^{-1}r(-z-s/2)^{-1}r(z+s).
$$
The upper member is one. With the chamber signs of `RhoFamily` the
quotient is $(1-B(z,s))/s$. Using `GammaOneStatement`, the limit at
$s=0$ for $z=2\pi i t$, $t\ne0$, times the input trace
$(\mathcal F^{-1}h)(t)$ is `weightedTrace h t` of `SL2RealKernel`.
In particular the sign is minus the derivative computed on p. 1070.
The single excluded frequency does not affect the Fourier integral.

The normalized member gives zero quotient limit and zero rational
weighted trace. In `compactCoefficient` the two terms use
`Archimedean.shiftedHeight` from IX.5.8, pp. 1078–1079. Their sum
vanishes for every cutoff, pair of contours and input trace.
The full normalization also gives zero correction, as in Arthur,
*The invariant trace formula I*, pp. 335, 338 and 340–342, specialized
to the fixed line. The comparison here concerns these scalar
normalizations and the rank-one subtraction.
