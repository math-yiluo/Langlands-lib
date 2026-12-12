# Proof of the support criterion for regular twisted orbits

Right multiplication by the Hermitian twist unit identifies twisted conjugation for \(\sigma\) with twisted conjugation for the compact involution and preserves the twisted norm. A regular elliptic norm has distinct diagonal entries of modulus one in a suitable basis. Choose unit-modulus square roots of these entries and use `exists_isTwistedConjugate_signedDiagonal` to obtain a compact representative. In the other direction, a compact representative has unitary norm, whose characteristic roots all have modulus one.

For a regular nonelliptic norm, the complement of the closed twisted orbit is an open neighbourhood of \(U(n)\). `cartanTubeNeighborhood` places every sufficiently small tube in this complement. The function descended to the twisted-centralizer quotient is then zero pointwise.
