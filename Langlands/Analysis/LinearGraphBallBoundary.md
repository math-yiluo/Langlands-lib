# Boundaries of ball sections along linear graphs

Let \(W\) be a finite-dimensional real normed space with its Borel
measurable structure and an additive Haar measure \(\mu\). For a continuous
linear height \(\ell:W\to\mathbb R\), `linearHeightGraph` sends \(w\) to
\((w,\ell(w))\) in the product with the \(\ell^2\) norm.
`norm_sq_linearHeightGraph` computes its squared norm as
\(\|w\|^2+\ell(w)^2\).

`measure_preimage_sphere_linearHeightGraph` shows that, for \(R>0\), the
set of \(w\) whose graph point has norm \(R\) has \(\mu\)-measure zero.
The graph map is a linear equivalence onto its range. The image of
\(\mu\) is Haar on that range, where the sphere is null by
`MeasureTheory.Measure.addHaar_sphere_of_ne_zero`. This also covers
dimension zero since the radius is positive.

`ae_linearHeight_ne_ballEndpoints` restricts the conclusion to the ball
\(\|w\|\le R\) in the base. Almost everywhere on that ball, \(\ell(w)\)
differs from both \(-\sqrt{R^2-\|w\|^2}\) and
\(\sqrt{R^2-\|w\|^2}\). Equality with either height would give
\(\|w\|^2+\ell(w)^2=R^2\) and put the graph point on the sphere.
`ae_linearHeights_ne_ballEndpoints` applies this simultaneously
to a finite family by taking the finite union of the exceptional sets.

The calculation supplies the avoidance of horizontal edges for a pole
whose imaginary height is linear in the transverse variables. In the
spherical cutoff used for the contour shift of Mœglin and Waldspurger,
the ball radius is \(2T\). The nullity follows from the Haar measure
theorem for spheres and the graph coordinates above.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. 22 (1989), 605–674,
§II.2, p. 646 and §III.6, p. 660.
