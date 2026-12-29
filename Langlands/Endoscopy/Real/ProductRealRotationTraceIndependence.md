# Detecting twisted traces on one component

`traceFunctional` is the linear functional $f\mapsto\operatorname{orientedTrace}(X,U,a,f)$ on the smooth test space of the group. Additivity follows by addition of integrated trace class operators. For scalar multiplication, move the scalar through the vectorwise integral and use linearity of the operator trace.

## Trace separation

Assume connected real points and a compact Cartan, and use Haar measure on the norm-one slice. Let $\pi_i$ be finitely many pairwise inequivalent irreducible unitary representations. Fix a surjective bounded operator $D_i$ on each representation space. Suppose the functionals $T_i$ satisfy `HasTwistedTraceOn` with these right factors for every test. Then `linearIndependent_of_twistedTrace` proves that the $T_i$ are linearly independent.

The proof adapts the translation argument of `GlobalCharacterSeparation`. The norm-one slice is the full group and the split Lie component is zero. Thus every smooth compactly supported test is allowed, and we push the measure forward by `fullSliceEquiv`. On such tests the integrated twisted operator is $A_i(f)=\pi_i(f)D_i$, by equality of the integrals on every vector.

Suppose $\sum_i c_i T_i=0$ and fix an index $j$. Take a test $f$ with $\pi_j(f)\ne 0$ using the matrix coefficient detection argument in `GlobalCharacterSeparation`. Since $D_j$ is onto, $A_j(f)\ne 0$. Left translation of the test gives

$$
\sum_i\operatorname{tr}\bigl(\pi_i(g)c_i A_i(f)\bigr)=0
\quad\text{for every }g.
$$

By `operatorTrace_comp_eq_zero_of_sum_eq_zero`, the translated traces vanish separately. By `unitaryTraceDetection`, $c_j A_j(f)=0$, so $c_j=0$.

## Interpolation on oriented classes

For any family of unitary lifts and any fixed component, the right factors are onto because the inverse group elements supply inverses. Distinct oriented classes have inequivalent chosen representatives by the defining quotient. Applying separation to each finite subset proves `traceFunctional_linearIndependent`. The singleton argument `exists_orientedTrace_ne_zero` needs only the one given lift.

For a finite subset, the map from tests to the tuple of traces is onto. Its dual is injective since a linear form on the tuple space is determined by its coordinate coefficients and the trace functionals are independent. Consequently `orientedTrace_interpolate` realizes arbitrary prescribed values on that subset by one test. There is no support constraint beyond membership in `TestFunction R 1`.
