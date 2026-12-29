# Complex Weil matrices for changes of Hilbert GL blocks

`IsGLCharacterParameter` relates a Hilbert GL block to the ordered
characters used in complex Levi assembly and in the two labelled GL
slots for a real unitary Levi. The changes of inducing data in
AGIKMS §1.7 motivate the following comparisons. Write $D_\chi(z)$ for
the diagonal Weil matrix `glParameter χ z`.

* `shiftCharacters χ t` multiplies every entry by the same imaginary
  character. It gives a parameter for the twist by
  $\|\det\|^{2it}$. The matrix becomes
  $N_{\mathbb C/\mathbb R}(z)^{it}D_\chi(z)$.
* `conjugateCharacters χ` gives a parameter for entrywise field
  conjugation of the group argument. The matrix is $D_\chi(\bar z)$.
* `inverseCharacters χ` reverses and inverts the characters. It gives a
  parameter for inverse transpose. The matrix is conjugate to
  $D_\chi(z)^{-1}$ by a single change of basis for all $z$. This is the
  contragredient matrix up to conjugacy because the matrix is diagonal.
* Applying the last two operations in sequence gives a parameter for
  pullback by inverse conjugate transpose. The resulting matrix is
  conjugate to $D_\chi(\bar z)^{-1}$.

These formulas are derived from the Hilbert parameter changes by
tracking the indices of the mapped and reversed lists, including the
casts from their lengths. The shift calculation evaluates the diagonal
entries using `imaginaryData_apply`. Inversion uses the reversal permutation
and evaluation at the inverse Weil element. Finally,
`IsGLCharacterParameter.unique_up_to_conjugacy` combines the permutation
comparison for a fixed Hilbert block with matrix conjugacy under
reordering. This also handles repeated characters and rank zero.
