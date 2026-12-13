# Nonexceptional principal series as ordinary targets

`IsRankTwoPrincipalTarget` means that an ordinary representation is
equivalent to normalized induction from a smooth pair whose ratio avoids
the residue-normalized absolute value and its inverse. This singles out
one case of the reverse implication in `KPRankTwoPrincipalSeriesStatement`.

`IsRankTwoPrincipalTarget.exists_nonquasicuspidal_lift` assumes the
covered induced character formula, good regular support and local
integrability of characters. At fixed compatible central characters, if
such a target has a genuine preimage, it has a nonquasicuspidal one.

Transport the lifting identity to the induced model. Good support and
local integrability imply a nonzero star value of the original preimage,
so `IsKPCharacterLift.rankTwo_trivial_on_roots` forces both parameters to
be trivial on the roots of unity of order dividing $n$. The lift already
implies ordinary irreducibility. Thus `exists_rankTwo_nonexceptional_lift`
constructs a genuine principal series preimage, and the inverse equivalence
transports its identity back to the given ordinary target.

To check the prescribed centre, evaluate the equivalence on a nonzero
vector under scalar action. The ordinary central character is the product
of the parameters by `rankTwoLinearPrincipal_scalar_eq`. Compatibility
on scalar powers and agreement on coefficients then give the prescribed
central character on the new preimage by `rankTwoAmbientCharacter_eq`.
