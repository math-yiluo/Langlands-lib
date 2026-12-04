# Picard torsion over a noetherian local base

`pic_eq_one_of_reducedClosedFibre` concerns a scheme \(X\) proper over a
noetherian local ring \(R\) with residue field \(k\), and an integer \(h\)
nonzero in \(k\). A Picard class \(L\) with \(L^h = 1\) whose pullback to the
reduced closed fibre is trivial is itself trivial.

Fix \(n > 0\) and let \(X_n\) be the base change of \(X\) to
\(R/\mathfrak m^n\). The reduced closed fibre maps into \(X_n\) by a closed
immersion, which is surjective because \(R/\mathfrak m^n \to k\) has nilpotent
kernel. Since \(X_n\) is noetherian, the ideal sheaf of this immersion is
nilpotent. As \(h\) is a unit in \(R\), it is invertible on \(X_n\).

The residue characteristic decides which hypothesis of
`pic_eq_one_of_nilpotent_pullback` applies:

- If it is a prime \(p\), then \(p\) is prime to \(h\) and vanishes on the
  reduced closed fibre.
- If it is zero, `globalUnits_surjective_of_proper_reduced_charZero` lifts global
  units from the reduced closed fibre to \(X_n\).

Thus the pullback of \(L\) to every \(X_n\) is trivial, and
`nonempty_iso_unit_of_trivial_on_thickenings` makes \(L\) trivial on \(X\).
