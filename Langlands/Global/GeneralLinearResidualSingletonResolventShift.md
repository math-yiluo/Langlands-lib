# Finite-radius singleton shift with a quadratic resolvent

Use the Euclidean centre coordinates \(e(x)+iw+\zeta u\), where \(e(x)\)
is the Euclidean image of the real centre vector \(x\), \(u\) is a real
unit vector and \(w\) is real and orthogonal to \(u\). Let \(p(w,\zeta)\)
be the sum of the squares of the block parameters on this line. The
fixed real exponents \(e_{ij}\) sum to zero in each interval. For
\(b\leq\Re\zeta\leq a\), the real part formula gives the upper bound
\[
B=\left(\|e(x)\|+\max\{|b|,|a|\}\right)^2+
  \sum_i\sum_j e_{ij}^2.
\]
This is `intervalLineQuadraticStripBound`. The unit length of \(u\)
gives \(\|(\Re\zeta)u\|=|\Re\zeta|\). Apply the triangle inequality
to the real centre and subtract the squared norm of the imaginary
centre. The finite sum of squares of affine functions makes
\(p(w,\cdot)\) entire.

`singletonPlaneResolventShift` uses the hypotheses of
`setIntegral_singletonPlaneShift`. Each difference between the singleton
centre and another interval centre has the same positive slope in the
direction \(u\). The finite set of candidate intervals excludes the
singleton and has distinct real centres with pairwise distance less
than \(1/2\). Their poles avoid both walls, and each interval whose pole
is crossed has the same block rank as the singleton.

The numerator is complex differentiable on the closed slice rectangle
for almost every transverse point in the closed ball of radius \(R>0\).
The unweighted wall integrands are integrable on their closed balls.
Each plane coefficient is strongly measurable and integrable on its
open plane ball. On each horizontal edge the unweighted integrand is
jointly integrable for the product of volume on the closed transverse
ball and Lebesgue measure on \((b,a]\).

For \(\Re z>B\), the real gap between \(z\) and the values of \(p\)
preserves the slice holomorphy after division by \(z-p(w,\zeta)\).
The same gap bounds the weighted integrands by a constant times the
respective unweighted ones. Fubini gives integrability of each
horizontal segment integral in the transverse variable.

The plane shift applied to the weighted numerator gives the wall
difference minus the plane residue sum as the upper horizontal integral
minus the lower one, with the original Euclidean residue density. The
spectral parameter in the plane contribution is evaluated at the pole.
`intervalLineQuadraticParameter_singletonPole_join` identifies that
parameter with the quadratic parameter of the joined blocks.

On the horizontal edges the imaginary vector has squared norm \(R^2\).
The horizontal resolvent theorem therefore makes the horizontal
difference holomorphic for \(\Re z>B-R^2\), giving the continuation of
the wall difference minus the residue sum.

The finite-radius contour uses the imaginary norm cutoff and singleton
step of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §II.2,
pp. 646–647 and §III.6, p. 660. The quadratic multiplier and half-plane
argument specialize Langlands, *On the Functional Equations Satisfied by
Eisenstein Series*, §7, immediately after (7.x), p. 179 in the retypeset
edition. Mœglin and Waldspurger cite that argument in §II.3, p. 649, to
remove the cutoff.
