# Gluing congruence lifts

`CongruenceLift.Lifting` expresses the unique lifting property on all flat
tests. It implies injectivity by taking the point to be the image of the
first proposed lift. The condition `Agree` is preserved under arbitrary
precomposition.

`AffineLifting.all` applies the affine condition to the affine cover of a
flat test. Any two local solutions agree on each affine chart of their
overlap by uniqueness there. The compatible maps therefore glue, and local
uniqueness makes the glued solution unique. Since a lift of a morphism over
the base is automatically over the base, this gluing can be done with
ordinary scheme morphisms. `of_cover` applies the same argument to the
pullback of an open cover of the base, this time with uniqueness directly
on the overlap. These two steps allow one to use the affine denominator
calculation on a curve covered by affine opens.
