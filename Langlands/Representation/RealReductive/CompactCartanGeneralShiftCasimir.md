# Trace Casimir for a general shift

These are derived lemmas for the translation argument of A. W. Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 12.26,
printed pp. 460–462, especially the Casimir computation (12.62) on p. 464.
They extend the calculation in `CompactCartanShiftCasimir` by keeping the
shift $\mu$ variable. Write $\rho$ and $\rho_K$ for the half sums of the
positive roots and the compact positive roots, respectively. All pairings
use the trace form of the given linear real reductive group.

`traceCasimirNoncompactAction_apply_of_shift_bottom` takes a vector $f$ of
weight $-\mu$ annihilated by all negative root spaces, where $\mu$ is
imaginary on the compact Cartan. For the opposite positive system $f$ is a
highest weight vector for both the full and compact Lie algebras. Subtraction
of their Casimir actions gives the noncompact action. The half sums for the
opposite system are $-\rho$ and $-\rho_K$, so the quadratic terms in $\mu$
cancel and the remaining scalar is $2\langle\rho-\rho_K,\mu\rangle$.

`lift_traceCasimir_apply_of_shift_bottomTensor` assumes imaginary $\lambda$
and $\mu$. The seed has Casimir scalar for $\lambda+\mu$ and lowest compact
highest weight $\nu_0=\lambda+\mu+\rho-2\rho_K$. The second factor has
positive-root shifts from the line of $f\ne0$ as above and a Cartan
involution acting by a nonzero scalar on $f$. The lemma applies
`lift_traceCasimir_apply_of_bottomTensorHighestWeight` with this noncompact
scalar to a nonzero compact highest vector of weight
$\nu_0-\mu=\lambda+\rho-2\rho_K$ in the tensor product. Expanding the
symmetric bilinear pairing cancels the shift terms and gives the full
Casimir scalar $\langle\lambda,\lambda\rangle-\langle\rho,\rho\rangle$.
