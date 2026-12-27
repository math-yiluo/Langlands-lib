# Pinning-vector transport from the chamber normalizers

The exceptional reflection tests in the approach motivated by the
normalization comparison of Mœglin–Waldspurger I.6.3 (13) use transport
on a family of simple pinning vectors. Here we derive the needed root
transport from the vector action.

Suppose $n$ realizes the action of $b$ on the embedded torus by twisted
conjugation and sends the $b$-translate of each vector with coefficients
$t$ to the vector with coefficients $\rho t$. In particular the vector
at one is fixed by this composite action. `PinnedVector.root_transport`
applies the torus action to this vector, moves the normalizer through
using compatibility of the two group actions, and compares the result
with applying $\rho$ to its coefficients. Injectivity of the vector family
gives equality of root values.

`PinnedVector.transport` also takes an inner vector $y$ fixed by the
composite of the inner word and $b$, and carried by the discrepancy $g$
to the specified member of the family. The common source is the
$b$-translate of that member. The factor $(b(g))^{-1}$ in the conjugated
inner word cancels the translated discrepancy. This gives the two vector
identities for `Adjacent.Transport`, given the weight formula at the chosen
member and invariance of the constant tuple.

`Sections.first_action` proves the normalizer hypothesis for the outer word
in an adjacent chamber. The absolute section change multiplies the original
word on the left by an embedded torus element, whose conjugation on this
torus is trivial. `Sections.transport` applies the vector result to these
chamber words.
