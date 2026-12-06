# Ordinary classes in a regular elliptic Harris stable class

The theorem `harrisRegularEllipticClasses` describes the ordinary real classes
inside a regular elliptic stable class. Choose a diagonalization at each real
place. For each root at the distinguished place, move it to the final
coordinate, which is the unique negative coordinate of the signature form.
The resulting diagonal tuples give a list of representatives. Each ordinary
class occurs once when the rank is at least three or there is another real
place. In rank two with a single real place, both entries of the list belong
to the same ordinary class.

The construction first diagonalizes the original point in the real group.
Regularity makes the diagonal entries pairwise distinct at each place. The
coordinate permutations preserve the squared norm of every entry and the
common multiplier. The diagonal tuples lift through the real matrix chart.
Permutation matrices in the complex splitting prove stable conjugacy.

For exhaustiveness, diagonalize any point in the same stable class. Its
placewise characteristic roots are the same, so the two diagonal orders
differ by permutations. Choose the representative that places the new
negative eigenvalue in the final coordinate. The remaining permutation
fixes that coordinate at the distinguished place and preserves the signature
form everywhere. Its matrices lift to an ordinary real conjugator.

A positive-multiplier conjugator carries the negative coordinate vector to
a vector of negative squared length. The latter vector has a nonzero final
coordinate, since the signature form is positive on nonzero vectors supported
on the other coordinates. The final coordinate of the eigenvector equation
forces the two negative eigenvalues to agree. A negative multiplier can
occur only in rank two with a single real place. In that case the
negative-multiplier exchange from `HarrisKottwitzRankTwoExchange` conjugates
the two orders.
