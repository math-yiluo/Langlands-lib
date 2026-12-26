# Proof of the doubled split binary packet calculation

`binaryTable` proves `BinaryTableStatement`. The split torus coordinate
gives commutativity of the identity subgroup and the table gives index
two. Apply `binaryParameter` for temperedness and unit modulus of the
weight, then `binaryTransfer` to obtain a weight line for each occurrence.
The diagonal matrix of the Weil action has two equal entries by
self-duality. Conjugating shows that the Weil matrix in the comparison
is scalar as well. Its only eigenvalue is the prescribed weight.
Surjectivity of reciprocity identifies every line character with the same
transport $\mu$. Inversion fixes this character.

At the identity, principal matching and ECR1 give a sum of character
values equal to two at cofinally small levels. The Arthur shift is zero
because the parameter is tempered. The sum forces the packet to be
nonempty. An open stabilizer of a nonzero weight vector then provides an
open kernel for $\mu$ and a subgroup $J$ inside it. By `BinaryPairing.classify`
every label is one of the two extensions from `binaryDouble`.

For each such line and compact open $K\le J$, the normalized indicator
acts as the identity. Factoring its translate through the line coordinate
computes the trace as the scalar by which the translating element acts.
At the identity each occurrence contributes one, giving the exact count.
At the reflection the trace is nonzero. The determinant action negates
this trace and also negates the pairing value at either generator. Thus
on the two occurrences it separates both maps. The component dual has
size two by `BinaryPairing.pairing`, so the pairing is bijective.

Now `binaryPairing` gives unitarity and the splitting on the original
occurrences. On a reflection translate the component is one, equal to
the determinant of either generator. The product of the pairing value
and the trace is $\kappa$ for each occurrence, since the pairing value
squares to one. Dividing the sum by the group index gives $\kappa$.
The assertion about matching tests follows by ECR2.
