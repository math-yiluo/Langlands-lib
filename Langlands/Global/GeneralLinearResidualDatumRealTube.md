# Uniform real tubes for local contour arguments

`realTube x ε` bounds the deviation of each real slot height from its value on the interval plane at `x` by the strict inequality with `ε`. Imaginary parts are unrestricted. The tube is open and contains the plane for positive `ε`.

`exists_strip_realTube` constructs a strip about a prescribed abscissa and a common auxiliary disc inside the tube at the corresponding base. In `perturbedLine_re` the imaginary transverse vector and the imaginary part of the line parameter drop out. Thus continuity in the real abscissa and the auxiliary complex variable suffices. A closed ball of radius `δ` in their product gives a width on each side and a positive radius `R = δ / (N + 1)` even if the required auxiliary disc has radius `N R`.

For any finite set of integer levels, `exists_realTube_gap` gives a positive tube width which also bounds from below the norm of each omitted factor for an ordered, equally labelled pair of intervals at those levels. `mem_alignedPairs_realPairs` identifies these omissions with nonzero differences at the base. Take a common positive lower bound for the finitely many nonzero absolute differences, adjoining one to allow an empty family, and divide it by three to absorb the two slot errors.

These are geometric estimates for the local clearing argument in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §§III.2 and III.6. They give uniform neighbourhoods for the auxiliary complex lines used in `HasClearedDiscGrowth`. Growth estimates for the coefficients themselves require analytic input.
