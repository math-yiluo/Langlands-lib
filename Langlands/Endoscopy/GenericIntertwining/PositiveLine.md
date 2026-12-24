# Positive directions on the unramified character torus

For the nonarchimedean continuation in the maximal reduction of AGIKMS v3, §§2.1–2.3, one needs to compare initial regions defined by strict inequalities. This module derives a common parameter filter `TorusLine.naturals` by sending the natural numbers tending to infinity into the complex parameter line. It is nontrivial.

For a line \(Y\) and a split torus mapping to the ambient group, `increment` is the unramified character of a unit step in the parameter. `slope` is its normalized real part on that torus. The additive law for the complex exponential gives `point_add_one`. Multiplication of the restricted characters adds normalized real parts, so `realPoint_natCast` obtains the value at each natural number \(n\) by adding \(n\) times the slope to the value at zero.

For a finite set of roots and a bilinear form \(B\), `eventually_threshold` assumes that each value of \(B\) on the slope and a root is strictly positive. For each root one can then take \(n\) larger than the prescribed threshold minus the starting value, divided by this positive pairing. Finiteness makes the resulting inequalities simultaneous for all sufficiently large \(n\).

`exists_with_slope` uses surjectivity of the normalized real part when the map of valuation images is injective. A logarithmic lift of the resulting character gives a direction through any prescribed initial character. For a nondegenerate form, `exists_positive` applies this construction to a real point of the strict zero-threshold region, using a cocharacter positive on the specified roots. No simultaneous choice of directions across different tori is asserted.
