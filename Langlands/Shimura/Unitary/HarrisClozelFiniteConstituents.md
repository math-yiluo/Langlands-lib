# Common constituents at each finite place of the Harris transfer

`commonFiniteConstituent_of_involution_equiv` starts with the actual
finite-place matching in `HarrisClozelRestrictedInvolutionStabilityStatement`
and an equivalence from the involutive pullback of the transferred summand.
For each place \(p\), the conjugate self-dual source compares inverse transpose
at its conjugate place with the transported source at \(p\). At the two
division places, `nonempty_equiv_comp_divisionLocalInvolution_of_divisionTransfer`
transports the Jacquet–Langlands character matching into the required local
equivalence. At the split places the comparison uses the split matrix charts.

The two division places are permuted by CM conjugation, and its complement is
preserved. The equivalence of local actions carries the original injection at
\(p\) into an injection at its conjugate place in the pullback. This gives a
common irreducible admissible constituent there. Since CM conjugation is
involutive, it gives a common constituent at every finite place.
