# The Schmid numerator from a weak rank-one equation

For real transverse rates $r_w$, complex real-linear wall weights $\nu_w$,
coefficients $a_w$, a common smooth factor $m$ and a nonzero complex
scale $u$, `schmidCartanWallFormula` is

$$F_{s,u,a}(z,t)=m(z,st^2)\sum_w u^{-1}a_w \exp(\nu_w(z)+u r_w t).$$

The reciprocal scale models division by the normal linear factor in the
denominator. The formula allows imaginary scales on the compact side.
Differentiation at $t=0$ kills the derivative of the common factor and
cancels the scale. The result is $m(z,0)$ times `schmidCartanNormalDerivative`
for the coefficients $a$.

Suppose a distribution on a product box about the wall satisfies the weak
rank-one equation with nonzero real radial scale, complex eigenvalue and
nondegenerate central form. Assume it has the `rankOneWallDensity` integral
on tests supported off zero for formulas $F_{1,1,a}$ and $F_{-1,u,b}$.
The measure in the central directions is locally finite Borel and positive
on nonempty opens, and the normal measure is Lebesgue. If $m(z,0)$ never
vanishes on the patch, `schmidCartanNormalDerivative_eqOn_of_radial` proves
normal derivative equality by `rankOneWallDerivative_eqOn_of_integral` and
cancellation of that factor.

`schmidSplitCartanExpansion_eq_numerator_of_radial` takes compact coefficients
given by the signs on a finite Weyl subset and zero elsewhere. It assumes
a nonempty patch, an involution reversing nonzero rates, the positive side
specified by the negative rates on the Weyl subset, wall weight fibers equal
to the reflection pairs, and polynomial growth along every split ray.
Applying `schmidSplitCartanExpansion_eq_numerator_of_normalDerivative` gives
the signed Schmid numerator on the patch. This derives the boundary condition
from the weak equation. The regular formulas and the growth estimate remain
hypotheses.
