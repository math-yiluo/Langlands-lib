# Swapping an entire Levi presentation

The comparison in AGIKMS §6.3, pp. 105–106, uses a tempered induction
and the co-tempered induction obtained by exchanging the two special
linear factors. The correction of packet labels requires that restriction
to the residual factor commute with the identification of component
groups. `SwapPresentationStatement` isolates this part of the comparison
from the operators and the assignment of the Aubert duals.

Assume that a common `BlockParameters` model with the conjugate-dual
character formula represents the local blocks up to change of basis,
the table presents each key, the block characters at each key are linearly
independent and one permutation satisfies `ExchangesAt` at every key.
The permutation exchanges the character arguments and preserves good
types.

* Given a tempered parameter whose swap is the given parameter, one can
  choose a `PacketTable.Swap` with this tempered parameter such that every
  good generator goes to the generator of its permuted label. This is
  `SwapComponent`. Equal labels may occur several times.
* Given Aubert rows for the ambient and residual keys whose swaps satisfy
  `SwapComponent`, any Levi presentation admits a presentation on the
  tempered side with the swapped residual key and the same number and
  order of general linear factors, each with the permuted label. The
  conclusion `Aligned` states compatibility of the two quotient maps
  with extension by zero from residual component coordinates.

The statement makes no assertion about identification of representation
spaces or compatibility of normalized intertwining operators.
