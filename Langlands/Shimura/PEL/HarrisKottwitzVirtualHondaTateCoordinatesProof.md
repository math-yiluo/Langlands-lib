# Endomorphism coordinates via inclusions and projections

`virtualPowerCoordinates` uses `AbelianScheme.pi`. On the underlying group
schemes it takes the product projections and defines each inclusion by its
components, the identity in one position and zero elsewhere. Postcomposing
the sum of the resulting coordinate projectors with every projection shows
that the sum equals the identity. Additivity and functoriality carry these
relations to the target category.

The auxiliary `matrix_coordinates` uses only those relations. It sends an
endomorphism to its entries and sends a matrix \((M_{ij})\) back to the
double sum of composites from projection \(j\) through \(M_{ij}\) to
inclusion \(i\). The coordinate identities collapse the sums in one
composite. The other composite is the original endomorphism with the
sum of coordinate projectors on each side. Linearity follows from
bilinearity of composition. The entry formula gives the identity matrix
on the identity map, and inserting a single sum of coordinate projectors
between two endomorphisms gives matrix multiplication in the stated order.
