# Assigning a single square denominator to each oriented wall

`chamberFactors` proves `ChamberFactorsStatement`. First apply
`ChamberScalar.one_wall` to each root. Several roots can become positive
at the same crossing, so using all their factors would count a wall
more than once.

Group the roots according to membership in all chambers. At an adjacent
move from $P$ to $Q$, the newly positive roots $Q\setminus P$ form one
such class whenever the difference is nonempty. Indeed their restrictions
are all positive multiples of the normal pointing into $Q$, hence have
the same sign at every chamber. Conversely, any root with that membership
pattern must be gained at the move. Choose a representative of each
class. Retain the polynomial of the representative if it is absent from
the base and replace all other polynomials by one.

Induct on the number of positive roots of the target absent from the
base. At the base the product is one and the scalar is a nonzero constant.
For the final crossing given by `RationalChambers.last_crossing`,
betweenness ensures that every root lost belongs to the base and every
root gained is absent from it. Thus the product changes by precisely the
retained polynomial of the gained class. Its square times the adjacent
ratio is a torus unit by `one_wall`. Multiplying by the unit obtained
for the preceding chamber gives the required conclusion.
