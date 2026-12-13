# The scalar kernel on the two-block contour

`blockSwapContourWeight` is the product of the source Fourier–Laplace
coefficient and the complex conjugate of the target coefficient after
conjugating its parameter. Complex conjugation commutes with the integral
defining the transform. The target transform can therefore be written
using the conjugated profile and a complex-linear parameter. For continuous
compactly supported profiles both factors are entire on the line. The
weight agrees with the product obtained by conjugating the compact-height
Gram integrand, apart from the constant measure normalization and the
Levi pairing itself.

For a meromorphic scalar function with the right half-plane pole profile,
`rightHalfPlanePoleNumerator` takes the meromorphic normal form of the
product with \(z-1\). Adding the order of the linear factor shows that the
numerator is analytic on the closed right half-plane. Its value at \(1\)
is the residue and is zero if the pole condition fails. On the boundary
of a rectangle avoiding \(1\), dividing the numerator by \(z-1\) recovers
the original function in meromorphic normal form.

`HasRightHalfPlanePoleProfile.verticalSegmentIntegral_shift` applies
the rectangle residue identity across \(1\). It retains both horizontal
integrals. This is the finite-contour calculation in the two-block case
of the contour shift in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §II.2.
