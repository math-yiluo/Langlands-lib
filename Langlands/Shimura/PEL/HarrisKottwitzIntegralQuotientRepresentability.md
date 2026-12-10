# Representability from the descended integral Harris class

`IntegralRepresentation.quotientRepresentation` classifies the points of the
finite free quotient from a coarse class whose pullback is the coarsening of
the universal fine class. The forward map is pullback of that class by the point.
The inverse is `IntegralRepresentation.quotientPoint`.

To check the inverse on classes, take a finite étale surjective lift to the
fine level. Pullbacks along that cover detect equality of the coarse classes.
To check the inverse on points, pull back the quotient projection along the
given point. This supplies a fine point over a finite étale surjection, where
the characterization of `quotientPoint` identifies the composites.
The natural transformation defined by the descended class is therefore an
isomorphism by Yoneda.

`IntegralRepresentation.exists_normalQuotient` constructs the underlying
finite free quotient from a separated finite type fine representative in
which each finite set lies in an affine open. Its structure morphism is
separated and of finite type by descent along the finite étale surjection.
