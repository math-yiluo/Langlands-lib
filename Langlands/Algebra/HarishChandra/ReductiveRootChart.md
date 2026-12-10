# Root charts of a reductive Cartan

`CartanCoordinates.toData` gives the adjoint matrices in a basis adapted to
the ordinary Cartan weight spaces. The given Cartan projection vanishes on
the nonzero weights. Hence the weights on the Cartan can be read from the
columns indexed by the zero weight. Mathlib's weight-chain nilpotence
theorem supplies nilpotence of each root adjoint.

`exists_rootPair` rescales the opposite basis vector using the
one-dimensionality of both root spaces. Its bracket with the chosen basis
vector is the coroot, on which the root takes the value two.
`not_associated_rootFactor` uses evaluation on Cartan vectors to identify
each root factor with the negative of its weight. Associated root factors
have proportional weights because the units in a polynomial ring over a
field are nonzero constants. Reducedness and uniqueness of the basis
indices then give the same or the opposite root. These root-space arguments
use Humphreys, *Introduction to Lie Algebras and Representation Theory*,
§§8–9, through Mathlib's semisimple root theory.
