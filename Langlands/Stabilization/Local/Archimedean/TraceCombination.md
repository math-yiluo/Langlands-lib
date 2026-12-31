# Finite sums and projection in the local trace formula

`TraceCombinationStatement` isolates two steps of the proof of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
IX.8.5, equations (4)–(6) and the concluding argument on printed pp. 1125–1127
(PDF 565–567). These steps apply equally to finite sums of chart formulas.

A `TraceSpaces.Piece` has an expansion on an auxiliary test space, a change
of geometric test satisfying `TraceControl.Controls`, and a matrix expressing
its characters in the common basis. The incoming estimates and integrability
of the individual matrix products are part of the data. All character tests
have the same domain `F`, so an evaluation on a transferred function must
already include transfer. `Piece.Expands` expresses the incoming formula on
the changed tests. `Piece.out` pushes its coefficient family to the common
indices by the matrix. In particular columns with empty fiber contribute zero.

Assume `TraceEstimatesStatement`, `TraceMatrixStatement` and finite support
of the common characters for each test. For a finite family of such expansions
and arbitrary complex weights, the same weighted sum of the outgoing
coefficients satisfies the smoothness and rapid estimates of IX.8.4 (i)–(ii)
and represents the weighted sum of the incoming functionals. The negative
endoscopic weights of (6) are allowed here.

The second assertion takes an expansion representing a functional pulled
back along a projection of the character tests. Suppose the projection has
a section whose values kill all character columns outside a set `s`.
Restricting the coefficients to `s` gives rapid coefficients representing
the original functional on the quotient tests, with characters evaluated
on this section (`TraceSpaces.restrict`). In the stable application the
section comes from the stable Paley–Wiener projection. This formulation
needs vanishing only on the section and makes no assertion of termwise
vanishing of unstable coefficients. Existence of the projection and section,
stability of the functional, and the choice of common affine indices are
external to these two assertions.
