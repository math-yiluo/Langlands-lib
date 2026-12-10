# Lowest weight in an adjoint exterior power

`exteriorAdjointLieHom` extends the complex adjoint action to the
exterior power by the derivation rule. In degree equal to the number
of positive roots of a compact Cartan, the wedge of one nonzero vector
from each negative root space is a nonzero vector of weight
\(-2\rho\). The theorem `exists_lowestWeightVector_exteriorAdjoint`
also shows that every negative root space kills this vector.

The chosen vectors are independent because they lie in distinct Cartan
root spaces. The Cartan action on their wedge adds the individual
weights. For a negative root vector, the derivation replaces one
wedge factor at a time by its bracket with that vector. A nonzero
bracket belongs to the space of the sum of the two negative roots.
This space is one-dimensional and has a different index from the
replaced factor. The corresponding wedge then vanishes by alternation.
