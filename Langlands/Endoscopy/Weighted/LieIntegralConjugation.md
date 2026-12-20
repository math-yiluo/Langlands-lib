# Integral torus conjugation on rational Lie vectors

`LieIntegralChart.conjugation` is the action of an integral ambient torus
point on the rational Lie algebra of the descended group. The construction
uses a matching chart, ambient roots, and a closed immersion of the split
torus over the splitting ring of integers with Galois equivariant geometric
inclusion. The descended group has connected reductive geometric fibre.

Extend a rational vector to the algebraic closure, act by
`LieMatchingChart.ambientAd` on the integral point's torus coordinates,
and use `GeometricLie.fixedEquiv` to return to the base field. This is
possible by `ambientAd_fixed`. Injectivity of scalar extension reduces the
composition law and linearity to those of the geometric action. The inverse
comes from the inverse integral point. For preservation of brackets, lift
the projected coordinates to a geometric point and use preservation by its
adjoint action. `extend_conjugation` identifies the extended result with
conjugation by any such lift.

`LieOrbitFactor.rationalFactor` evaluates the geometric orbit factor on the
extended vector. `factor_conjugation` computes its change under forward
conjugation by lifting into the isotropy group and applying `factor_adjoint`
and `character_eq`. The multiplier is the value of `LieIntegralChart.character`
on the integral point. For the inverse automorphism the multiplier is its
reciprocal. These are consequences of the orbit factor and the geometric
action and hold for every rational vector.
