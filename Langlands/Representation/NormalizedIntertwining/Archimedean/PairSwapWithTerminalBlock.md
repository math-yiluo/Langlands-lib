# A pair swap with a fixed terminal block

`PairSwapWithTerminalBlockStatement` lifts a surjective intertwiner
from the induction of two ordered admissible blocks to the induction
in the opposite order, with the corresponding exponents exchanged.
The lift exchanges the first two blocks in a three-block induction
and keeps its admissible terminal block and complex exponent fixed.
The theorem applies over the real and complex fields.

The proof applies `appendInducedSurjection` to the given pair
intertwiner. It describes each resulting triple by prepending the
first coefficient to the ordered pair of remaining coefficients.
The two descriptions agree at each of the three positions in rank,
coefficient and exponent. Transport along these equalities gives
surjectivity in the stated three-block presentation.
