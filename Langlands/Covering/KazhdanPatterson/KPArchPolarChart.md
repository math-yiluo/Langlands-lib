# A polar section on a real matrix cover

Let $g$ have positive determinant and write $A=g/\sqrt{\det g}$. Use the four coordinates
$$
t=A_{11}+A_{22},\quad w=A_{12}-A_{21},\quad x=A_{11}-A_{22},\quad y=A_{12}+A_{21}.
$$
`polarMatrix` inverts this linear change. Its determinant formula and `lengthParam_polar` give $L^2=t^2+w^2=4+x^2+y^2$ with $L$ positive. The open set `polarDomain` requires positive determinant and $L+t>0$. This is the region where the scalar half-angle weight is positive on the positive component.

`polarCoord` takes the logarithm of the central radius, $v=w/(L+t)$, $x$ and $y$. The map `polarChart` is defined on all of $\mathbb R^4$. It recovers $L$ from $x,y$ and uses the stereographic formulas
$$
 t=L(1-v^2)/(1+v^2),\qquad w=2Lv/(1+v^2)
$$
to form a matrix of determinant one. It then restores the central scale. `polarChart_coord` proves reconstruction on the open set by the determinant and length identities.

`exists_polarSection` uses Mathlib's lifting theorem for maps from a simply connected, locally path connected space. Lift the chart through a covering homomorphism with the origin sent to the identity, then precompose with `polarCoord`. This gives a function continuous on `polarDomain` that is a section there and maps the identity to the identity. No homomorphism property is asserted for the section.

`triangle_sq_mem_polarDomain` uses positivity of the normalized trace on squared triangular slices. `OnEllipse.mem_polarDomain` uses nonvanishing of the skew entry on each open ray. Thus these coordinate integrals can be evaluated along this section.
