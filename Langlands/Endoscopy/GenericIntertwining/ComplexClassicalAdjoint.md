# Complex classical parameters in the adjoint matrix model

The split parameter structure of `ClassicalAdjointParameter` takes matrices of
the **standard representation of the dual group** as input to its adjoint
action. This module constructs that input for the diagonal representatives
of `ComplexClassicalTemperedParameter`. In each case the Weil group is
$W_{\mathbb C}=\mathbb C^\times$ and the Galois character is trivial.

## Ordered characters

For a tuple $\chi=(\chi_1,\ldots,\chi_n)$, `standardCharacters b χ` takes the
first $n$ characters in order and the inverses in reverse order at the end.
A remaining middle coordinate is trivial. Here `b` is the **matrix** family,
so `.oddSO` includes the middle coordinate and `.sp` omits it. `standardData`
performs the same operations with `ComplexCharacterData.inverse` and
`ComplexCharacterData.trivial`. `dataCharacter_standardData` verifies that
passing to characters commutes with this construction.

`standardCharacters_apply` identifies each coordinate with the corresponding
`SplitBC.weight`. Thus the tuple stays unitary, and by equality on the diagonal
`glParameter_standardCharacters` gives exactly the split matrix of the Weil
parameter. `rev_standardCharacters` identifies the characters at reversed
indices as inverses. `det_standardCharacters` pairs them in the determinant
product using index reversal. A fixed index has trivial character since it is
outside the first and last $n$ indices. This includes the empty matrix and the
one-dimensional odd matrix.

## Split cocycles and compact closure

For the dual Gram matrix of `ClassicalAdjoint.gram`, multiplication by a
diagonal matrix on the left and right multiplies each antidiagonal entry by
one whenever reversed entries are inverses. This works for either sign of the
entry. Together with determinant one this proves `mem_adjoint_group`.
`adjointDiagonal` packages such a diagonal homomorphism as a
`ClassicalAdjoint.Parameter L .split 1`. The block condition holds for every
standard Levi $L$ since each nonzero entry has equal indices. The cocycle
identity reduces to multiplication. The construction does not require the
auxiliary assertion `Twist.Fits` about the Galois action of a particular Levi.

For unitary characters, `isCompact_closure_glParameter` proves compactness in
$\mathrm{GL}_N(\mathbb C)$ itself. `circleDiagonal N` maps a product of $N$
unit circles to invertible diagonal matrices. Its continuity follows from
continuity of the entries and of inversion on the product of circles. The
image is compact and closed and contains the range of the diagonal Weil
homomorphism. The closure of the range is therefore compact.
`adjointDiagonal_bounded` expresses this as `ClassicalAdjoint.Parameter.Bounded`.

## Correspondence with the Hilbert representation

| Group of the representation | Constructor | Dual standard dimension |
| --- | --- | --- |
| $\mathrm{Sp}_{2n}$ | `symplecticAdjoint` | $2n+1$ |
| $\mathrm{SO}_{2n+1}$ | `oddAdjoint` | $2n$ |
| $\mathrm{SO}_{2m+2}$ | `evenAdjoint` | $2m+2$ |

Each constructor specializes `adjointDiagonal`. Its `_apply` theorem equates
its Weil values to `dualParameter` or `evenParameter`, and `_bounded` applies
the circle argument to the standard tuple. The three `_of_parameter` theorems
start with `IsBCParameter` or `IsEvenParameter`. They extract the same unitary
inducing data and unitary principal series equivalence, together with the
bounded diagonal cocycle and a single element of the dual group conjugating
all its values to the given parameter. In even dimension the conjugator is
special orthogonal. The diagonal representative belongs to the chosen dual
Levi, while the conjugating element is only required to belong to the ambient
dual group. These identifications preserve the hypotheses needed to obtain the
initial parameter relation from a tempered representation.
