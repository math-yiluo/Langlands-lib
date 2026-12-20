# Conjugacy and the invariant of the transported section vector

This is a step in the argument of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 3.5.4 (p. 45), using the character description
of Propositions 2.4.2 and 2.4.7 and Lemma 2.4.4 (pp. 33–37).

For a map of framed cameral covers from the parameter $d$ to the parameter
$c$, `ConjugateAt` asks that the ambient tangent of the section centralizer
at $c$ and its transport to $d$ be conjugate over a test. The conjugating
element is defined on the test and pulled back to its first-order thickening.
`vector_invariant_of_conjugate` assumes that the original tangent represents
the section at $c$. If the tests with this conjugacy property jointly detect
maps to the invariant base, the transported vector has invariant $c$. The
Lie chart converts conjugation to the adjoint action, so invariance and the
section equation give equality on each such test.

`conjugateAt_of_evaluation` reduces this condition to recognizing conjugacy
from equal evaluations at one pair of frames restricted to the thickening.
The proof uses naturality of the frame map and the evaluation formula for
transport of a tangent.

`Coordinates` writes a frame's Cartan lift on an affine test in the split
pinning, and `Diagonalizes` records regularity and a group element carrying
the corresponding toral vector to the Kostant section. For a normalized
cameral evaluation, `conjugate_of_values` uses these data for two lifts in
the same outer frame. The split comparison writes each group element as a
conjugate of a torus point. Equality of evaluations gives equality on every
character after cancelling the coordinate isomorphisms. Split characters
separate the points, so the ratio of the two conjugators carries one group
element to the other. This calculation works over algebras with nilpotents.
The existence of suitable frames and diagonalizing elements is separate.
