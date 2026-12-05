# Integrability of a simple pole along a ball edge

`ballEdgePoleKernel` is the reciprocal of the norm of the difference
between a point on the horizontal edge and a pole with fixed real part
\(s\) and imaginary part \(\ell(w)\), linear in the transverse point
\(w\). `integrable_ballEdgePoleKernel` proves integrability on the
product of a closed transverse ball of positive radius \(R\) and the
real interval \((a,b]\), for either edge.

Write \(H=\pm\sqrt{R^2-\|w\|^2}\) and
\(\rho=\sqrt{\|w\|^2+\ell(w)^2}\). The identity
\(|H-\ell(w)|\,|H+\ell(w)|=|R-\rho|(R+\rho)\) bounds \(|R-\rho|\)
by \((1+\|\ell\|)|H-\ell(w)|\). The reciprocal pole norm is then
bounded almost everywhere by a constant times
\(|r-s|^{-1/2}|\rho-R|^{-1/2}\).

The real factor is locally integrable on the line. The linear height
graph carries Haar measure to Haar measure on its range, where the
graph-radius factor is integrable on bounded balls by radial
integration. The singular sets \(r=s\) and \(\rho=R\) have measure
zero. The product bound gives joint edge integrability.

This estimate concerns the horizontal edges in the bounded-height
singleton contour shift of Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)*, §III.6, p. 660.
