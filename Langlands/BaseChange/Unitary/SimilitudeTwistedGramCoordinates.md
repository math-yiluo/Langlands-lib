# Twisted Gram coordinates in the norm quotient

A `GramReference` is a solution of the cyclic norm and resolution equations for the given diagonal element. Its fixed-algebra parameter need not be the Gram of any conjugator. For a point $y$ with a witness, compare its ambient unit and Gram parameter with this reference. A coordinate is the resulting class modulo the image of the resolution.

`exists_twistedGramCoordinate` uses the common cyclic product and the Gram equation to apply `exists_cyclicResolution_coordinate`. Under fixed-unit descent and Hilbert 90, `IsTwistedGramCoordinate.isTwistedConjugate_iff` combines the witness comparison with the equivalence criterion for cyclic resolution coordinates. It identifies twisted conjugacy of any two such points with equality of their classes, including independence from the choice of witness for one point.
