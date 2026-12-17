# Compact relative cochains for a fixed compact type

For a compact type $\tau$ and a module $C$ for the intermediate pair
$(\mathfrak g,L\cap K)$, `compactCochains` takes the relative cochains
of $(\mathfrak k,L\cap K)$ with values in $\operatorname{Hom}(\tau,C)$.
The group action on the coefficients is conjugation and the Lie algebra
acts by the difference of the actions on the target and the source.
These are the cochains used to test a compact multiplicity.

`isFiniteVector_linHom` bounds the images of all translates of a map by
the sum of the orbit spans of the images of a basis. These spans are
finite-dimensional by local finiteness of the target. Thus the derivative
formula for the Hom action applies. In `compactHom_deriv` the inverse
curve on the source contributes the negative Lie action.

`mem_compactCochains_iff` reduces membership to vanishing on tuples
with a compact Levi argument and equivariance for the compact Levi
group. The Lie algebra identity follows by differentiating group
equivariance and using the tangent span of the compact intermediate
pair. For coinduced coefficients, `HasRootGeometry.gradedCochain`
specializes the identity to the grading element, which lies in the
compact Levi algebra because it commutes with itself.
