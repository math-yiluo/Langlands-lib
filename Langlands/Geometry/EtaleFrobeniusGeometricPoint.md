# The point operator of a Frobenius lift from a finite-field model

Let `f₀` be the structure morphism of a scheme over a finite field and `F` a lift of a power of its Frobenius along `pr`. For a point `y` fixed by `F`, `geometricPointSectionsIso` identifies the sections in the local operator of the identity correspondence with the sections of the model coefficients pulled back along `y ≫ pr`.

The intertwining identity first uses that the local structure of `frobeniusCoefficient` is obtained by transporting the absolute Frobenius comparison on the model. The identity-correspondence base-change law moves the operator to the projected point. Removing the identity leg gives the point operator there, which acts by pullback along inverse Frobenius on the point field with the coefficient identification from the commuting triangle.
