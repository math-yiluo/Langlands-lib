# From cone forms to real Jordan orbital integrals

Fix \(x^2=\varepsilon^2=1\) and put
\(J=\left(\begin{smallmatrix}x&\varepsilon\\0&x\end{smallmatrix}\right)\).
For a nonzero right-invariant Borel measure \(\nu\) finite on compact sets
on \(Z_G(J)\backslash G\), `integrable_orbit` and `orbitalIntegral_eq`
prove absolute integrability and the formula
\[
  \int_{Z_G(J)\backslash G} f(g^{-1}Jg)\,d\nu
   = \operatorname{quotientScale}(\nu)\int_{\mathbb R^2}
      f(\operatorname{point}_{x,\varepsilon}(r,v))
       \frac{dr\,dv}{\sqrt{r^2+v^2}}
\]
for every smooth compactly supported group test. The scale is the
positive mass in the logarithmic unit square of `RealConeMeasure`.
In particular the formula handles a supplied compatible quotient
measure without presuming that its square has mass one.

`chartTest` evaluates the test at the conjugate given by `chartLift`.
For each \(r\ne0\), put \(b=\varepsilon e^t\) and
\(v=(b-r^2/b)/2\). Then \((b+r^2/b)/2=\varepsilon\sqrt{r^2+v^2}\).
These equations identify the upper row with \((x+r,b)\), so equality of
trace and determinant identifies the conjugate in `orb_chartLift`.
The bijection \(t\mapsto v\) has absolute derivative
\(\sqrt{r^2+v^2}\) by `vCoord_bijective`, `vCoord_deriv` and `wCoord_sq`
from `RealJacobian`. This cancels the density in `Cone.form`.

The one-dimensional change of variables applies to integrability, the
integral and the integral of the norm. The product integrability criterion
and `Cone.integrable` therefore give `integrable_chartTest`, since the
exceptional first coordinate \(r=0\) is null. Fubini gives
`integral_chartTest`. Finally `ae_chart` and `chartLift_chart` identify
the quotient integrand almost everywhere with the pullback of `chartTest`.
Apply `map_chart` for the asserted scale.
