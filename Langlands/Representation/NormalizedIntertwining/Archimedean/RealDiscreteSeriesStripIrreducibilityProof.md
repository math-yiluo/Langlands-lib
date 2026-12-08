# Irreducibility of ordered real discrete series induction in the open unit strip

`realDiscreteSeriesStripIrreducibility` chooses a singleton real Langlands
parameter for each discrete series block. The twisted list has the correct
rank and is in Langlands order because the original real exponents vanish.
Every twisted singleton contributes one Mœglin datum with real exponent
\(\operatorname{Re}(s_i)\). In the case of two characters a link would make
the difference a nonzero integer. A link involving a discrete datum would
make one of the oriented differences a nonnegative half-integer plus a
positive integer. The proof takes real parts and uses the strip bound to
rule out both possibilities.

The unlinked list satisfies `realStandardIrreducibleCriterion`. The inverse
of `LeviTensor.exists_realInducedEquiv` takes every stable subspace of the
induced module to a stable subspace of the standard module. Injectivity
and surjectivity of the equivalence transfer the bottom and top cases.
