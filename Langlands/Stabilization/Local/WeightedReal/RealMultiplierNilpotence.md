# Local nilpotence on the supported real dual

`RealMultiplierNilpotenceStatement` gives a sufficient condition for
the generalized eigenvector property used in character separation.
The motivation is Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, V.2.1, pp. 496–497, (8) and the recovery of
summands in the proof of (6). The support convention is that of
`ArchOrbital.supported` on the real orbital quotient of `RealGeometric`
as in I.5.2, pp. 120–122.

Write \(A\) for `realArchOrbital V D h` with the regular orbital measures
of `SourceData` and the Endoscopy convergence statement
`Transfer.Archimedean.OrbitalStatement`. Let \(m\) be smooth and constant
on each twisted conjugacy class, with \(m|_S=0\). Assume
`JetDual.Realized (A.Local S)`. This means that every algebraic linear
functional on the continuous dual of the local test quotient is evaluation
at some element of that quotient. For instance, `JetDual.realized_of_closedEmbedding`
gives this condition for a closed linear realization by a product of
complex coordinates.

For every continuous form \(\delta\) supported on \(S\), there is an
integer \(n\geq 0\), depending on the form and the multiplier, such that
\[
  \delta\bigl(A.\mathrm{proj}(m^n f)\bigr)=0
  \qquad\text{for every compact smooth test } f .
\]
Here the power in Lean is iteration of `smoothTestMul V hm`, with no
change in orbital measures. For a character with constant value on the
support one can subtract that value to obtain such a multiplier.

This is a derived local criterion. It uses the small cardinality of
smooth tests and the existence of a smooth reciprocal near \(S\) for
each nonzero scalar shift of \(m\). It does not assert that every support
admits a closed coefficient realization or that an exponent works for all
distributions on the same support.
