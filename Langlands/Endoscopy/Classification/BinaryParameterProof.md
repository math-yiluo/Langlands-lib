# Proof of the rank-one description for split binary parameters

`Langlands.Endoscopy.Classification.binaryParameter` proves [`BinaryParameterStatement`](BinaryParameter.md).

The proof of `binaryParameter` first treats the full parameter domain as an abstract group. The sign condition gives a symmetric invertible Gram matrix $A$ by `parityMatrix`. Over the complex numbers, the associated quadratic form is equivalent to the one with Gram matrix

$$J=\begin{pmatrix}0&1\\1&0\end{pmatrix}.$$

Both associated bilinear forms separate vectors by invertibility. `gramCongruent_of_equivalent` then gives a basis change $C$ with $C^tJC=A$. This use of quadratic forms follows the symmetric case of the basis change in `SplitBCDualProof`.

In these coordinates, write the image of an arbitrary group element as $M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$. The equation $M^tJM=J$ gives $ad+bc=1$ and $ac=bd=0$. The determinant condition gives $ad-bc=1$. Thus $ad=1$, so $b=c=0$. The first diagonal entry defines a character with the second entry as inverse. The same basis works for the entire group.

Each of the two complex special linear groups is its own commutator subgroup by `Matrix.SL2.commutator_eq_top`, using $2^2\ne 1$. The character therefore factors through the Weil projection. `parameterConjugation` carries all the A-parameter conditions to the diagonal representative. Continuity of the first matrix entry and its inverse gives a continuous Weil character, which `RankOne.fieldCharacter` descends along the specified reciprocity map. Triviality on the Arthur group proves temperedness. Interchanging the two special linear factors fixes this very representative and gives co-temperedness.

The first diagonal entry has bounded norm by compactness of the closure of the Weil image. Reciprocity is surjective, so the field character is bounded. The positive and negative powers argument of `norm_one_of_bounded_character` gives norm one. A simultaneous conjugating matrix between any two diagonal representatives has a nonzero entry in its first row. Depending on the column, cancellation at this entry identifies the second choice of weight with the first or its inverse on every Weil element. Surjectivity gives the same equality on the field units. Finally, trace is unchanged by the coordinate lift and by conjugation, and the trace of the diagonal matrix is the claimed sum.
