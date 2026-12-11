# The extremal face of a finite set of normalized exponents

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Lemma 3.4, chooses an extremal exponent and then puts the remaining
inequalities on its complementary Levi. The opposite sign of the
exponent on the selected face is the one used in Chapter IV,
Theorem 4.11.

`ParabolicPair.extremalChamberFace` implements the comparison for a
finite nonempty set of normalized exponents. For each exponent
\(\xi\), it projects the trace dual of \(-\operatorname{Re}\xi\) onto
the closed chamber. This projection maximizes the function
\(-2\operatorname{Re}\xi(H)-\operatorname{tr}(H^2)\) for the trace
pairing on the split component. The proof chooses the exponent with
largest such value and takes the parabolic determined by its
projection \(H\).

A direction in the split component of that parabolic preserves the
vanishing roots at \(H\), so small perturbations in either sign
remain in the chamber. The projection inequality therefore
identifies the real restriction of the exponent with minus the
trace pairing against \(H\). Another exponent with the same split
restriction gives the same value at \(H\), so \(H\) maximizes its
function as well. A positive direction of the complementary zero
Levi is an allowed one-sided perturbation and is trace-orthogonal
to \(H\). The projection inequality then gives the nonnegative
real part on the zero Levi closed chamber.
