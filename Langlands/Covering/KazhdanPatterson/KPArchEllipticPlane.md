# Plane integration for real elliptic orbits

For the matrix with rows $(u,t)$ and $(0,1/|u|)$, where $u\ne 0$, the sum of squared entries divided by two is
$$H(u,t)=1+\tfrac12((u-u^{-1})^2+t^2).$$
`ellipticHeight` uses this last expression on the whole plane. The exceptional line has measure zero. The function is measurable and strictly greater than one almost everywhere.

`measurePreserving_ellipticShift` shows that $u\mapsto u-u^{-1}$ preserves real Lebesgue measure. Indeed, $u\mapsto -1/u$ interchanges the two half-lines while fixing the value of this function. Transporting the negative half-line to the positive one adds a density $1/u^2$ to the unit density, exactly the derivative of the increasing map $u\mapsto u-u^{-1}$ from the positive half-line onto the real line. The proof uses nonnegative integrals to identify the measures.

For $b>0$ and a measurable complex-valued $f$, `integral_ellipticHeight` gives
$$b\int_{\mathbb R^2}f(bH(u,t))\,du\,dt=2\operatorname{vol}(B_{\mathbb C}(0,1))\int_b^\infty f(w)\,dw.$$
Apply the measure-preserving substitution in the first coordinate, identify the plane with the complex numbers, use `integral_shift_norm_sq` and rescale the ray. The identity uses the Bochner integral convention including nonintegrable functions.
