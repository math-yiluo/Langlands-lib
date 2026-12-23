# Geometric coefficients for the finite Tate class

In *Global rigid inner forms*, §3.2, Kaletha writes the coefficient module of
$\alpha_3(E,S)$ as functions on $S_E$ with values in $S$-units modulo the
constant functions. Here we work after passage to geometric units
$\bar F^\times$, with the absolute Galois action. In particular the divisibility
argument here concerns geometric units only.

`Index.PlacesAbove` is the disjoint union over $v\in S$ of cosets of the
image of the decomposition group. `placeAt` gives the translate of a chosen
place and `shift` acts by left translation. `Index.PlaceRatios` is the image
of the map taking $f$ to the matrix $x(a,b)=f(a)/f(b)$. Two functions give the
same matrix precisely when their quotient is constant. The identity
$x(a,b)x(b,c)=x(a,c)$ permits changing the reference place in a pairing.

`PlaceRatios.pow_surjective` takes roots of a representing function point by
point, using algebraic closedness. The Galois action conjugates values and
translates both arguments by the inverse image in the finite quotient.
`locallyConstant_smul` uses the openness of the subgroup defining the quotient
and local constancy of all finitely many unit orbits to prove local constancy
of the orbit map of a matrix.
