# Integrability and resolvents of singleton contour edges

`singletonHorizontalEdgePoint` evaluates either horizontal edge of the
finite-radius contour in the singleton step of the interval contour shift.
The sign \(\varepsilon\) is \(1\) on the upper edge and \(-1\) on the lower
edge. The transverse variable is in the closed ball of radius \(R>0\),
and the real coordinate ranges over \((b,a]\), with \(b\leq a\). For a unit
direction, orthogonality gives the two heights
\(\pm\sqrt{R^2-\|w\|^2}\) on the sphere of radius \(R\).

`integrable_singletonHorizontalEdge` proves joint integrability for a
measurable, essentially bounded numerator divided by the product of
the original first-block crossing factors. The finite crossing set excludes
the singleton, its real centres are pairwise distinct and less than \(1/2\)
apart, and the chosen direction gives a common nonzero slope for the
singleton differences. Each crossing factor is this slope times the
difference from a simple pole, and the poles have distinct real parts. The
minimum gap between the real parts is positive when there are at least
two poles. At each real coordinate, all poles other than a closest one
are therefore at real distance at least half the gap. This bounds the
reciprocal of the product of the pole norms by a constant times the sum
of the one-pole kernels. Each kernel is integrable by
`integrable_ballEdgePoleKernel`. For an empty product, the edge has finite
measure.

`differentiableOn_singletonHorizontalResolvent_of_bounded` applies
`differentiableOn_singletonHorizontalResolvent` to this integrand for a unit
direction. It gives
holomorphy after division by the difference between the resolvent
variable and the quadratic interval parameter, on the right half-plane
specified by the real interval bounds, the contour radius, and the block
exponents.

The imaginary norm cutoff and the first-block crossing factors are those
of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §II.2,
pp. 646–647 and §III.6, p. 660. Slicing the cutoff yields the two horizontal
heights. The quadratic multiplier and its half-plane estimate specialize
Langlands, *On the Functional Equations Satisfied by Eisenstein Series*,
§7, immediately after (7.x), p. 179 in the retypeset edition. Mœglin and
Waldspurger cite this argument in §II.3, p. 649, to remove the cutoff.
