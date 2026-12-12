# Finite descent at the framed generic point

`CMHarrisFramedPointPotentialGoodReductionStatement` asks for potential good
reduction of the framed abelian family at points of its represented component
over finite extensions of the completion.

The connected component is locally of finite type over the number field
because it is open in the smooth represented level. The framed geometric
point is the factor of the original point through this component. Its
structural map is the prescribed embedding into the algebraic closure of
the completion. Finite field descent gives a point over a finite extension
of the completion together with both of these compatibilities.

`cmHarrisFixedPointLocalGoodReduction_of_potentialGoodReduction` applies the
finite local model comparison at that descended point. The resulting good
model has the maps needed to compare closed-fibre Frobenius with Tate
monodromy at the original framed point.
