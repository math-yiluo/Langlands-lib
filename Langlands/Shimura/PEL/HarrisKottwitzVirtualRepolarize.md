# Replacing the polarization of a reference

For a virtual reference $Z$, a fixed unit $b$ and $q\in\mathbf Q^\times$,
`VirtualReference.repolarize` retains the abelian scheme, twist, algebra
action, dual witness and prime-local scalar. Its new form is
$q\lambda\circ\rho(b)$. The input `hp` witnesses that this form is a
rational polarization. The commutant property moves $\rho(b)$ past both
the action and Frobenius. Associativity and rational linearity then give
the Rosati identity and the Frobenius pullback identity with exactly the
original multiplier.

The construction is designed to transfer the local comparisons of a
reference to a polarized virtual datum. `repolarize_form` identifies the
new form at the identity with the original form changed by $q\rho(b)$.
`changedBy_repolarize` uses the identity rational isomorphism and the
scalar $q^{-1}$ in `VirtualReference.ChangedBy`. Finally,
`realizes_repolarize` takes matching away and at $p$ for the original
object with change $q\rho(b)$. By the form identity these comparisons
witness `VirtualDatum.Realizes` for the new object with the very same
Dieudonné realization and period.
