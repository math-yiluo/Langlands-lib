# Pointed classes of complex points through a connected chart

The pointed class of a complex point of the Harris CM tower at level `V` is the
moduli class it represents, evaluated at the complex field test. This module
computes it through a chart: a componentwise admissible base `T`, a map `g`
from `T` to the representing base, and an arrow `k` from the field test to `T`.

- `cmHarrisComplexPointedClassEquiv_eq_pullback`: the pointed class of a point
  factoring as `k ≫ g` is the field-test evaluation of the pullback along `k`
  of the class of `g`.
- `fieldTestComponent`, `chartComponentArrow` and `chartPoint`: the component
  of the field test, the arrow to the image component of `T`, and the
  underlying morphism from `Spec ℂ` to that component.
- `cmHarrisComplexPointedClassEquiv_eq_evaluation`: the pointed class is the
  evaluation at the identity point of the pullback of the unpointed class of
  `g` on the image component.
- `classTowerBaseChangeAlong_classOf`: aligned pullback of a class is the class
  of the pulled-back representative, for any presentation of the target
  structure map.
- `chartClass` is the class of `g` on the image component, and
  `cmHarrisComplexPointedClassEquiv_eq_classOf` states the result: if the
  chart class is represented at a geometric point `a₀` by a datum `x₀`, then
  the pointed class of the complex point is the class of the pullback, along
  the chart point, of the transport of `x₀` along any isomorphism of fibre
  functors from `a₀` to the chart point.

This makes the moduli interpretation of the representing scheme explicit on
complex points.
