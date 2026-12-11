# The compact Casimir on a highest weight vector

Let \(\rho_K\) be half the sum of the compact positive roots inside the
chosen positive system. For a highest weight vector of the complexified
compact Lie algebra with imaginary weight \(\mu\), the compact trace Casimir
acts by \(\langle\mu+2\rho_K,\mu\rangle\) for the trace pairing in
`rootPairing`. This is the compact Casimir eigenvalue used in Knapp,
*Representation Theory of Semisimple Groups* (1986), p. 464.

The proof uses the sorted compact root basis. On the complexified Cartan,
\(-iH_\mu\) is the trace dual of the linear extension of \(\mu\), where
\(H_\mu\) represents its imaginary part under the negative real trace form.
`SortedWeightBasis.lift_casimir_apply_of_highestWeight` expresses the eigenvalue
as the weight and the positive basis weights evaluated on this dual vector.
The positive basis weights label the compact roots bijectively, so their sum
contributes \(\langle 2\rho_K,\mu\rangle\).
