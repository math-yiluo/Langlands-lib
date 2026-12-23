# Reflection of even special orthogonal flags

In the even orthogonal matrix models of `ArchimedeanReflection`, the
determinant-reversing element \(\epsilon\) acts on the special orthogonal
group by conjugation. The results below derive its action on the flag
data of `ArchimedeanFormGradings` from the matrix conventions for the
classical groups in AGIKMS, §§1.1–1.3.

## Action on the pair

`ClassicalForm.epsilonPerm` exchanges the two middle indices in the
split model and is the identity in the nonsplit model. Multiplying a
diagonal matrix by the reflection on the left gives the same matrix as
multiplying the reflection on the right of the permuted diagonal. This
entrywise computation proves `epsilon_ad_diagonal`. In the split case
the transposition commutes with reversal, so labels that are opposite
on paired axes still have this property after permutation
(`epsilonPerm_dual`).

For such labels \(l\), `epsilon_specialFlag` identifies the reflected
parabolic pair with the special orthogonal pair for
\(l\circ\mathrm{epsilonPerm}\). Indeed, the regular element is diagonal
with entries \(-l(i)\), and `Grading.ofPair_pair` recovers the pair from
its grading. Thus `epsilon_specialFlag_fixed` applies to every such
nonsplit flag and to split flags with equal middle labels.

## The residual split plane

Suppose the split labels are monotone, self-dual and have precisely two
zero indices. `residual_mid` gives equality of the two middle labels.
Self-duality forces both to vanish, exhausting the zero indices. This
identifies `epsilonMiddlePlane` and proves `epsilon_residual_fixed`.

Although the pair is fixed, its split part contains a nonzero vector
sent to its negative (`epsilon_residual_line`). The diagonal vector has
entries \(1,-1\) on the middle axes and zero elsewhere. Membership
follows from `ResidualPlane.direction_mem`, and evaluation at the first
middle axis proves nonvanishing. The diagonal conjugation formula
exchanges the two nonzero entries.
