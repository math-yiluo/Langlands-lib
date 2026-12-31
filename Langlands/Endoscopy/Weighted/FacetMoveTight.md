# Pulling directions through a move

`Move.tight_link` makes the tight entries of `FacetMoveMatrix` into the
relation `Wild.Link` of `FacetMoveLinks`. The two positions can differ. This
extends the torus argument of `FacetNonTameTorus` using the two properties of
the residue action obtained in `FacetMoveSupport`.

For a target direction vanishing on tame blocks, evaluate its values under
any additive character of the rationals into the multiplicative group of the
algebraic closure of the residue field. The resulting diagonal action comes
from the split torus. It fixes the image of the Cartan pointwise, since this
image is supported on tame blocks. Conjugating back therefore gives another
torus point by the Cartan centralizer criterion. On each active output of a
root line, its input eigenvalue equals the target scaling factor.

`Wild.pull_of_action` chooses one output per root. The character identities
extend the selected rational values to a functional on the weight lattice,
and separation by characters gives the same value for every other related
output. Tameness of the shift differences gives vanishing on tame inputs
and handles the toral input. For tight entries, the grid supplies this
tameness. `Move.contact` in the two directions and the toral pair give
nonempty rows and columns.
