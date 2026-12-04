# Selection by matching supercuspidal tests

`exists_supercuspidalMatchingSelection` starts with an inverse coefficient
whose cutoff has nonzero trace on the prescribed supercuspidal. The positive
form in `SupercuspidalCutoffPseudoCoefficient` supplies the functional. A
smooth functional on the division partner is scaled to give the same value
at the identity, and the matching of cutoff coefficients gives the test on
division units. That matching is the explicit hypothesis
`SupercuspidalCoefficientDivisionMatchingStatement` of the theorem; the module
does not prove it.

The trace vanishes on an inequivalent division representation with the same
scalar action of the uniformizer by cutoff Schur orthogonality. For each
other scalar action in the finite family, subtract its scalar times the
current pair from its simultaneous translate by the uniformizer. This kills
that action and preserves previous vanishing. The common scalar character of
the prescribed pair ensures a nonzero split trace at every step. Matching and
vanishing of split constant terms are preserved by both operations.

The coefficient matching and character relation use Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, 1984,
Introduction §g (pp. 36–37) and §B.2.a (p. 83). The finite sequence of scalar
translations follows from their covariance with the trace distribution.
